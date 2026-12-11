cat << 'EOF' > ~/chess-coach/app.py
import io
import os
import re
import math
import time
import sqlite3
import threading
import traceback
import requests
import chess
import chess.pgn
import chess.engine
from flask import Flask, Response, render_template_string, redirect, url_for, jsonify, request

app = Flask(__name__)
USERNAME = "CRWilhorn"
STOCKFISH_PATH = "/usr/games/stockfish"
DB_PATH = os.path.expanduser("~/chess-coach/games.db")
HEADERS = {"User-Agent": "ChessCoachAnalyzer/3.2 (username: CRWilhorn)"}

DEPTH = 22
MAX_MOVE_TIME = 2.0
MULTIPV = 3
THREADS = 2
HASH_MB = 256
MAX_STORED_GAMES = 30
POLL_INTERVAL_SECONDS = 300

WP_BLUNDER_DROP = 12.0
WP_SHARP_GAP = 14.0
MAX_TURNING_POINTS = 8

CLK_RE = re.compile(r"\[%clk\s+(\d+):(\d+):(\d+(?:\.\d+)?)\]")

sync_lock = threading.Lock()
sync_status = {
    "running": False,
    "current_game": "",
    "queue_pos": "",
    "move_current": 0,
    "move_total": 0,
    "percent": 0,
    "completed_count": 0,
    "last_checked": "Starting...",
}


def init_db():
    with sqlite3.connect(DB_PATH) as conn:
        conn.execute("""
            CREATE TABLE IF NOT EXISTS games (
                url TEXT PRIMARY KEY,
                end_time INTEGER,
                title TEXT,
                pgn TEXT,
                briefing TEXT
            )
        """)


def cp_to_win_prob(cp):
    cp_clamped = max(-1500, min(1500, cp))
    return 50.0 + 50.0 * (2.0 / (1.0 + math.exp(-0.00368208 * cp_clamped)) - 1.0)


def score_to_cp(score_obj, pov_color):
    return score_obj.pov(pov_color).score(mate_score=1500)


def parse_clk_seconds(comment):
    if not comment:
        return None
    m = CLK_RE.search(comment)
    if not m:
        return None
    h, mins, secs = int(m.group(1)), int(m.group(2)), float(m.group(3))
    return h * 3600.0 + mins * 60.0 + secs


def format_clk_rem(secs):
    if secs is None:
        return "n/a"
    total_mins = int(secs // 60)
    rem_secs = secs - (total_mins * 60)
    return f"{total_mins:02d}:{rem_secs:04.1f}"


def fmt_piece_sq(board, sq):
    piece = board.piece_at(sq)
    if piece is None:
        return chess.square_name(sq)
    return f"{piece.symbol().upper()}{chess.square_name(sq)}"


def audit_board_after_move(board_after, move, mover_color):
    opp_color = not mover_color
    to_sq = move.to_square
    to_sq_name = chess.square_name(to_sq)

    att_sqs = sorted(board_after.attackers(opp_color, to_sq))
    def_sqs = sorted(board_after.attackers(mover_color, to_sq))

    attackers_str = ", ".join(fmt_piece_sq(board_after, sq) for sq in att_sqs) if att_sqs else "none"
    defenders_str = ", ".join(fmt_piece_sq(board_after, sq) for sq in def_sqs) if def_sqs else "none"

    loose_pieces = []
    for piece_type in (chess.QUEEN, chess.ROOK, chess.BISHOP, chess.KNIGHT):
        for sq in sorted(board_after.pieces(piece_type, mover_color)):
            n_att = len(board_after.attackers(opp_color, sq))
            n_def = len(board_after.attackers(mover_color, sq))
            if n_def == 0 or n_att > n_def:
                tag = "undefended" if n_def == 0 else f"{n_att}v{n_def}"
                loose_pieces.append(f"{fmt_piece_sq(board_after, sq)}({tag})")

    loose_str = ", ".join(loose_pieces) if loose_pieces else "none"
    return f"Board Audit ({to_sq_name}): Attackers=[{attackers_str}] | Defenders=[{defenders_str}] | Loose Mover Pieces=[{loose_str}]"


def fetch_recent_games(limit=MAX_STORED_GAMES):
    archives_url = f"https://api.chess.com/pub/player/{USERNAME}/games/archives"
    resp = requests.get(archives_url, headers=HEADERS, timeout=15)
    resp.raise_for_status()
    archives = resp.json().get("archives", [])
    if not archives:
        return []

    collected = []
    for archive_url in reversed(archives):
        r = requests.get(archive_url, headers=HEADERS, timeout=15)
        r.raise_for_status()
        month_games = r.json().get("games", [])
        for g in reversed(month_games):
            if g.get("rules") == "chess" and "pgn" in g and "url" in g:
                collected.append(g)
                if len(collected) >= limit:
                    return collected
    return collected


def safe_variation(board, pv_moves, max_len=5):
    if not pv_moves:
        return "(none)"
    try:
        return board.variation_san(pv_moves[:max_len])
    except Exception:
        return " ".join(m.uci() for m in pv_moves[:max_len])


def analyze_game(pgn_text, depth=DEPTH):
    game = chess.pgn.read_game(io.StringIO(pgn_text))
    if game is None:
        return None, None

    white = game.headers.get("White", "?")
    black = game.headers.get("Black", "?")
    result = game.headers.get("Result", "?")
    opening = game.headers.get("ECOUrl", "Unknown").split("/")[-1]
    time_control = game.headers.get("TimeControl", "?")
    user_color = chess.WHITE if white.lower() == USERNAME.lower() else chess.BLACK

    try:
        base_secs = float(str(time_control).split("+")[0])
    except ValueError:
        base_secs = None

    nodes = list(game.mainline())
    total_plies = max(len(nodes), 1)
    sync_status["current_game"] = f"{white} vs {black} ({opening})"
    sync_status["move_total"] = total_plies
    sync_status["move_current"] = 0
    sync_status["percent"] = 0

    limit = chess.engine.Limit(depth=depth, time=MAX_MOVE_TIME)
    engine = chess.engine.SimpleEngine.popen_uci(STOCKFISH_PATH)

    ply_records = []
    prev_clk_by_color = {chess.WHITE: base_secs, chess.BLACK: base_secs}

    try:
        engine.configure({"Threads": THREADS, "Hash": HASH_MB})
        board = game.board()

        for ply_idx, node in enumerate(nodes, start=1):
            move = node.move
            sync_status["move_current"] = ply_idx
            sync_status["percent"] = int((ply_idx / total_plies) * 100)

            if board.is_game_over():
                break

            info = engine.analyse(board, limit, multipv=MULTIPV)
            mover = board.turn
            fen_before = board.fen()
            san_played = board.san(move)
            move_num = board.fullmove_number

            cur_clk = parse_clk_seconds(node.comment)
            prev_clk = prev_clk_by_color.get(mover)
            if cur_clk is not None and prev_clk is not None:
                spent_secs = max(0.0, prev_clk - cur_clk)
            else:
                spent_secs = None
            if cur_clk is not None:
                prev_clk_by_color[mover] = cur_clk

            pv1_move = info[0]["pv"][0] if info[0].get("pv") else None
            pv1_cp_mover = score_to_cp(info[0]["score"], mover)
            pv1_wp_mover = cp_to_win_prob(pv1_cp_mover)
            pv1_san = safe_variation(board, info[0].get("pv", []), 5)

            if len(info) > 1 and info[1].get("pv"):
                pv2_cp_mover = score_to_cp(info[1]["score"], mover)
                pv2_wp_mover = cp_to_win_prob(pv2_cp_mover)
                pv2_san = safe_variation(board, info[1]["pv"], 4)
            else:
                pv2_cp_mover = pv1_cp_mover
                pv2_wp_mover = pv1_wp_mover
                pv2_san = None

            if len(info) > 2 and info[2].get("pv"):
                pv3_cp_mover = score_to_cp(info[2]["score"], mover)
                pv3_san = safe_variation(board, info[2]["pv"], 4) if (pv1_cp_mover - pv3_cp_mover) <= 150 else None
            else:
                pv3_san = None

            pv1_cp_user = score_to_cp(info[0]["score"], user_color)
            pv1_wp_user = cp_to_win_prob(pv1_cp_user)
            refutation_san = safe_variation(board, info[0].get("pv", []), 4)

            board.push(move)
            board_audit_line = audit_board_after_move(board, move, mover)

            ply_records.append({
                "ply_idx": ply_idx,
                "move_num": move_num,
                "mover": mover,
                "mover_name": white if mover == chess.WHITE else black,
                "opp_name": black if mover == chess.WHITE else white,
                "is_user": (mover == user_color),
                "move": move,
                "san": san_played,
                "fen": fen_before,
                "spent_secs": spent_secs,
                "rem_secs": cur_clk,
                "board_audit": board_audit_line,
                "pv1_move": pv1_move,
                "pv1_wp_mover": pv1_wp_mover,
                "pv1_san": pv1_san,
                "pv2_wp_mover": pv2_wp_mover,
                "pv2_san": pv2_san,
                "pv3_san": pv3_san,
                "pv1_cp_user": pv1_cp_user,
                "pv1_wp_user": pv1_wp_user,
                "refutation_san": refutation_san,
            })

        if not board.is_game_over() and ply_records:
            end_info = engine.analyse(board, limit)
            terminal_cp_user = score_to_cp(end_info["score"], user_color)
            terminal_wp_user = cp_to_win_prob(terminal_cp_user)
            terminal_refutation = safe_variation(board, end_info.get("pv", []), 4)
        else:
            if board.is_checkmate():
                winner = not board.turn
                terminal_cp_user = 1500 if winner == user_color else -1500
            else:
                terminal_cp_user = 0
            terminal_wp_user = cp_to_win_prob(terminal_cp_user)
            terminal_refutation = "(game over)"
    finally:
        engine.quit()

    candidates = []
    prev_was_opp_blunder = False

    for i, rec in enumerate(ply_records):
        if i + 1 < len(ply_records):
            after_cp_user = ply_records[i + 1]["pv1_cp_user"]
            after_wp_user = ply_records[i + 1]["pv1_wp_user"]
            opponent_reply_pv = ply_records[i + 1]["refutation_san"]
        else:
            after_cp_user = terminal_cp_user
            after_wp_user = terminal_wp_user
            opponent_reply_pv = terminal_refutation

        before_cp_user = rec["pv1_cp_user"]
        before_wp_user = rec["pv1_wp_user"]

        mover_wp_before = rec["pv1_wp_mover"]
        mover_wp_after = after_wp_user if rec["is_user"] else (100.0 - after_wp_user)
        wp_loss = max(0.0, mover_wp_before - mover_wp_after)
        sharp_gap = max(0.0, rec["pv1_wp_mover"] - rec["pv2_wp_mover"])
        played_best = (rec["move"] == rec["pv1_move"])

        tag = None
        impact_score = 0.0
        note = ""
        force_include = False

        if rec["is_user"]:
            is_won_game_slip = (before_wp_user >= 80.0) and (after_wp_user < 75.0 or wp_loss >= 10.0)
            if wp_loss >= WP_BLUNDER_DROP:
                tag = "[YOU - MISS]" if sharp_gap >= WP_SHARP_GAP else "[YOU - BLUNDER]"
                impact_score = wp_loss
                note = f"Dropped {wp_loss:.1f}% win prob"
                if is_won_game_slip:
                    force_include = True
            elif is_won_game_slip:
                tag = "[YOU - SLIP]"
                impact_score = max(wp_loss, 12.0)
                note = f"Won-game slip: dropped {wp_loss:.1f}% win prob from winning position"
                force_include = True
            elif played_best and prev_was_opp_blunder:
                tag = "[YOU - PUNISH]"
                impact_score = max(sharp_gap, 15.0)
                note = "Capitalized on opponent's mistake with top engine move"
            elif played_best and sharp_gap >= WP_SHARP_GAP:
                tag = "[YOU - GREAT]"
                impact_score = sharp_gap
                note = f"Found sharp only-move (+{sharp_gap:.1f}% WP over 2nd best)"

            prev_was_opp_blunder = False
        else:
            if wp_loss >= WP_BLUNDER_DROP:
                tag = "[OPP - MISS]" if sharp_gap >= WP_SHARP_GAP else "[OPP - BLUNDER]"
                impact_score = wp_loss
                note = f"Opponent dropped {wp_loss:.1f}% win prob (gave you an opening)"
                prev_was_opp_blunder = True
            else:
                prev_was_opp_blunder = False
                if played_best and sharp_gap >= WP_SHARP_GAP:
                    tag = "[OPP - GREAT]"
                    impact_score = sharp_gap
                    note = f"Opponent found sharp only-move (+{sharp_gap:.1f}% WP over 2nd best)"

        if tag:
            prev_rec = ply_records[i - 1] if i > 0 else None
            mover_spent = f"{rec['spent_secs']:.1f}s" if rec["spent_secs"] is not None else "n/a"
            mover_left = format_clk_rem(rec["rem_secs"])
            if prev_rec is not None and prev_rec["spent_secs"] is not None:
                opp_spent = f"{prev_rec['spent_secs']:.1f}s"
                opp_left = format_clk_rem(prev_rec["rem_secs"])
                clock_line = (
                    f"Clock: {rec['mover_name']} spent {mover_spent} ({mover_left} left) | "
                    f"{rec['opp_name']} spent {opp_spent} on prior move ({opp_left} left)"
                )
            else:
                clock_line = (
                    f"Clock: {rec['mover_name']} spent {mover_spent} ({mover_left} left) | "
                    f"{rec['opp_name']} spent n/a on prior move (n/a left)"
                )

            candidates.append({
                "ply_idx": rec["ply_idx"],
                "impact": impact_score,
                "force_include": force_include,
                "tag": tag,
                "note": note,
                "rec": rec,
                "clock_line": clock_line,
                "before_cp_user": before_cp_user,
                "after_cp_user": after_cp_user,
                "before_wp_user": before_wp_user,
                "after_wp_user": after_wp_user,
                "opponent_reply_pv": opponent_reply_pv,
            })

    forced = [c for c in candidates if c["force_include"]]
    remaining = sorted(
        [c for c in candidates if not c["force_include"]],
        key=lambda x: x["impact"],
        reverse=True,
    )
    slots_left = max(0, MAX_TURNING_POINTS - len(forced))
    top_moments = forced + remaining[:slots_left]
    top_moments.sort(key=lambda x: x["ply_idx"])

    formatted_moments = []
    for m in top_moments:
        rec = m["rec"]
        move_prefix = f"{rec['move_num']}." if rec["mover"] == chess.WHITE else f"{rec['move_num']}..."
        alt_lines = []
        if rec["pv2_san"]:
            alt_lines.append(f"  2nd Best Line: {rec['pv2_san']}")
        if rec.get("pv3_san"):
            alt_lines.append(f"  3rd Best Line: {rec['pv3_san']}")
        alt_block = ("\n" + "\n".join(alt_lines)) if alt_lines else ""

        formatted_moments.append(
            f"{m['tag']} Move {move_prefix} {rec['san']} — {m['note']}\n"
            f"  Your Win Prob: {m['before_wp_user']:.1f}% -> {m['after_wp_user']:.1f}% "
            f"(Eval: {m['before_cp_user']/100:+.2f} -> {m['after_cp_user']/100:+.2f})\n"
            f"  {m['clock_line']}\n"
            f"  {rec['board_audit']}\n"
            f"  FEN: {rec['fen']}\n"
            f"  Engine Best Line: {rec['pv1_san']}{alt_block}\n"
            f"  Follow-Up / Refutation: {m['opponent_reply_pv']}"
        )

    title = f"{white} vs {black} ({result}) — {opening}"
    header = (
        f"Game: {white} (White) vs {black} (Black) | Result: {result}\n"
        f"Opening: {opening} | Time Control: {time_control} | Depth: up to {depth} (MultiPV={MULTIPV})\n"
        + "=" * 60
    )
    moments_block = (
        "\n\n".join(formatted_moments)
        if formatted_moments
        else "Quiet/accurate game — no win-probability swings >= 12% detected."
    )
    full_briefing = (
        f"{header}\n\n"
        f"KEY TURNING POINTS (Top {len(formatted_moments)} by Win-Prob Impact):\n{moments_block}\n\n"
        + "=" * 60
        + f"\nFULL PGN:\n{pgn_text.strip()}"
    )
    return title, full_briefing


def run_sync_worker():
    if not sync_lock.acquire(blocking=False):
        return
    sync_status["running"] = True
    sync_status["current_game"] = "Fetching archives from Chess.com..."
    sync_status["queue_pos"] = ""
    sync_status["percent"] = 0
    try:
        init_db()
        recent = fetch_recent_games(MAX_STORED_GAMES)
        with sqlite3.connect(DB_PATH) as conn:
            to_analyze = [
                g for g in recent
                if not conn.execute("SELECT 1 FROM games WHERE url = ?", (g["url"],)).fetchone()
            ]
            for idx, g in enumerate(to_analyze, start=1):
                sync_status["queue_pos"] = f"Game {idx} of {len(to_analyze)} new"
                try:
                    title, briefing = analyze_game(g["pgn"])
                    if title and briefing:
                        conn.execute(
                            "INSERT INTO games (url, end_time, title, pgn, briefing) VALUES (?, ?, ?, ?, ?)",
                            (g["url"], g.get("end_time", 0), title, g["pgn"], briefing),
                        )
                        conn.commit()
                        sync_status["completed_count"] += 1
                except Exception:
                    print(f"Failed analyzing {g['url']}:")
                    traceback.print_exc()

            conn.execute("""
                DELETE FROM games WHERE url NOT IN (
                    SELECT url FROM games ORDER BY end_time DESC LIMIT ?
                )
            """, (MAX_STORED_GAMES,))
            conn.commit()
    except Exception:
        traceback.print_exc()
    finally:
        sync_status["running"] = False
        sync_status["current_game"] = ""
        sync_status["queue_pos"] = ""
        sync_status["percent"] = 0
        sync_status["last_checked"] = time.strftime("%Y-%m-%d %H:%M:%S")
        sync_lock.release()


def auto_sync_loop():
    time.sleep(3)
    while True:
        run_sync_worker()
        time.sleep(POLL_INTERVAL_SECONDS)


threading.Thread(target=auto_sync_loop, daemon=True).start()


HTML = """
<!doctype html>
<title>Stockfish Coach Briefing</title>
<body style="font-family: monospace; max-width: 900px; margin: 2rem auto; background: #111; color: #eee; padding: 0 1rem;">
  <div style="display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 10px; margin-bottom: 0.5rem;">
    <h2 style="margin: 0;">Stockfish Coach ({{ games|length }}/{{ max_games }} Games | Depth {{ depth }})</h2>
    <div style="display: flex; flex-wrap: wrap; gap: 8px;">
      <a href="/sync"
         style="background: #2563eb; color: #fff; padding: 10px 14px; text-decoration: none; border-radius: 6px;">
        Force Check Now
      </a>
      <button type="button" onclick="copySelected(this)"
              style="background: #16a34a; color: #fff; border: none; padding: 10px 14px; font-family: monospace; font-size: 14px; cursor: pointer; border-radius: 6px;">
        Copy Selected (<span class="sel-count">0</span>)
      </button>
      <button type="submit" form="export-form"
              style="background: #334155; color: #fff; border: 1px solid #475569; padding: 10px 14px; font-family: monospace; font-size: 14px; cursor: pointer; border-radius: 6px;">
        Download Selected (<span class="sel-count">0</span>) .txt
      </button>
    </div>
  </div>

  <div style="display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 8px; margin-bottom: 1.5rem;">
    <p style="color: #888; font-size: 12px; margin: 0;">
      Auto-syncs every {{ poll_mins }} min | Last checked: <span id="last-checked">{{ status.last_checked }}</span>
    </p>
    <div style="display: flex; gap: 6px; font-size: 12px;">
      <button type="button" onclick="selectTop(3)"
              style="background: #1f2937; color: #93c5fd; border: 1px solid #374151; padding: 4px 10px; font-family: monospace; cursor: pointer; border-radius: 4px;">
        Select Top 3
      </button>
      <button type="button" onclick="selectAll(true)"
              style="background: #1f2937; color: #d1d5db; border: 1px solid #374151; padding: 4px 10px; font-family: monospace; cursor: pointer; border-radius: 4px;">
        Select All
      </button>
      <button type="button" onclick="selectAll(false)"
              style="background: #1f2937; color: #9ca3af; border: 1px solid #374151; padding: 4px 10px; font-family: monospace; cursor: pointer; border-radius: 4px;">
        Clear
      </button>
    </div>
  </div>

  <div id="progress-box" style="display: {{ 'block' if status.running else 'none' }}; background: #172554; border: 1px solid #3b82f6; padding: 14px 16px; border-radius: 8px; margin-bottom: 1.5rem;">
    <div style="display: flex; justify-content: space-between; margin-bottom: 6px; font-size: 13px;">
      <span><strong>Analyzing:</strong> <span id="cur-game">{{ status.current_game }}</span></span>
      <span style="color: #93c5fd;"><span id="queue-pos">{{ status.queue_pos }}</span> &bull; Ply <span id="ply-count">{{ status.move_current }}/{{ status.move_total }}</span> (<span id="pct-text">{{ status.percent }}</span>%)</span>
    </div>
    <div style="background: #0f172a; border-radius: 999px; height: 10px; overflow: hidden; border: 1px solid #1e40af;">
      <div id="progress-fill" style="background: #3b82f6; height: 100%; width: {{ status.percent }}%; transition: width 0.3s ease;"></div>
    </div>
  </div>

  {% if not games %}
    <p>Auto-sync started. Your analyzed games will appear automatically as each one finishes.</p>
  {% endif %}

  <form id="export-form" method="POST" action="/download">
  {% for game in games %}
    <div class="game-card" style="background: #1a1a1a; border: 1px solid #333; border-radius: 8px; padding: 1rem; margin-bottom: 1.5rem;">
      <div style="display: flex; justify-content: space-between; align-items: center; gap: 10px; margin-bottom: 0.75rem;">
        <label style="display: flex; align-items: center; gap: 10px; cursor: pointer; font-size: 15px; color: #93c5fd;">
          <input type="checkbox" class="game-cb" name="selected_urls" value="{{ game[0] }}"
                 {% if loop.index <= 3 %}checked{% endif %}
                 onchange="updateSelectionCount()"
                 style="width: 17px; height: 17px; accent-color: #3b82f6; cursor: pointer;">
          <strong>#{{ loop.index }} — {{ game[1] }}</strong>
        </label>
        <button type="button" onclick="copyOne('briefing-{{ loop.index }}', this)"
                style="background: #333; color: #fff; border: 1px solid #555; padding: 6px 12px; font-family: monospace; cursor: pointer; border-radius: 4px; flex-shrink: 0;">
          Copy Briefing + PGN
        </button>
      </div>
      <pre id="briefing-{{ loop.index }}" style="background: #111; padding: 1rem; border-radius: 6px; white-space: pre-wrap; max-height: 320px; overflow-y: auto; margin: 0;">{{ game[2] }}</pre>
    </div>
  {% endfor %}
  </form>

  <script>
    let initialCompleted = {{ status.completed_count }};

    function updateSelectionCount() {
      const checked = document.querySelectorAll(".game-cb:checked").length;
      document.querySelectorAll(".sel-count").forEach(el => el.innerText = checked);
    }

    function selectTop(n) {
      document.querySelectorAll(".game-cb").forEach((cb, idx) => {
        cb.checked = idx < n;
      });
      updateSelectionCount();
    }

    function selectAll(state) {
      document.querySelectorAll(".game-cb").forEach(cb => cb.checked = state);
      updateSelectionCount();
    }

    function fallbackCopy(text) {
      const ta = document.createElement("textarea");
      ta.value = text;
      ta.setAttribute("readonly", "");
      ta.style.position = "fixed";
      ta.style.top = "-9999px";
      ta.style.left = "-9999px";
      document.body.appendChild(ta);
      ta.focus();
      ta.select();
      ta.setSelectionRange(0, ta.value.length);
      let ok = false;
      try {
        ok = document.execCommand("copy");
      } catch (e) {}
      document.body.removeChild(ta);
      return ok;
    }

    async function copyText(text, btn, successLabel) {
      let copied = false;
      if (navigator.clipboard && window.isSecureContext) {
        try {
          await navigator.clipboard.writeText(text);
          copied = true;
        } catch (e) {}
      }
      if (!copied) {
        copied = fallbackCopy(text);
      }
      const orig = btn.innerHTML;
      btn.innerText = copied ? successLabel : "Copy failed — use Download";
      setTimeout(() => {
        btn.innerHTML = orig;
        updateSelectionCount();
      }, 1800);
    }

    function copyOne(id, btn) {
      const text = document.getElementById(id).textContent;
      copyText(text, btn, "Copied!");
    }

    function copySelected(btn) {
      const cards = Array.from(document.querySelectorAll(".game-card")).filter(
        card => card.querySelector(".game-cb").checked
      );
      if (cards.length === 0) {
        alert("Select at least one game first.");
        return;
      }
      const blocks = cards.map(card => card.querySelector("pre").textContent);
      const sep = String.fromCharCode(10, 10) + "#".repeat(70) + String.fromCharCode(10, 10);
      copyText(blocks.join(sep), btn, "Copied " + cards.length + "!");
    }

    document.getElementById("export-form").addEventListener("submit", function (e) {
      const checked = document.querySelectorAll(".game-cb:checked").length;
      if (checked === 0) {
        e.preventDefault();
        alert("Select at least one game to download.");
      }
    });

    updateSelectionCount();

    setInterval(async () => {
      try {
        const res = await fetch("/status");
        const data = await res.json();
        const box = document.getElementById("progress-box");
        if (data.running) {
          box.style.display = "block";
          document.getElementById("cur-game").innerText = data.current_game;
          document.getElementById("queue-pos").innerText = data.queue_pos;
          document.getElementById("ply-count").innerText = data.move_current + "/" + data.move_total;
          document.getElementById("pct-text").innerText = data.percent;
          document.getElementById("progress-fill").style.width = data.percent + "%";
        } else {
          box.style.display = "none";
          document.getElementById("last-checked").innerText = data.last_checked;
        }
        if (data.completed_count > initialCompleted) {
          window.location.reload();
        }
      } catch (e) {}
    }, 2000);
  </script>
</body>
"""


@app.route("/")
def index():
    init_db()
    with sqlite3.connect(DB_PATH) as conn:
        rows = conn.execute(
            "SELECT url, title, briefing FROM games ORDER BY end_time DESC LIMIT ?",
            (MAX_STORED_GAMES,),
        ).fetchall()
    return render_template_string(
        HTML,
        games=rows,
        depth=DEPTH,
        max_games=MAX_STORED_GAMES,
        status=sync_status,
        poll_mins=POLL_INTERVAL_SECONDS // 60,
    )


@app.route("/status")
def status():
    return jsonify(sync_status)


@app.route("/sync")
def sync():
    if not sync_status["running"]:
        threading.Thread(target=run_sync_worker, daemon=True).start()
    return redirect(url_for("index"))


@app.route("/download", methods=["GET", "POST"])
def download():
    init_db()
    selected_urls = request.form.getlist("selected_urls") if request.method == "POST" else []
    with sqlite3.connect(DB_PATH) as conn:
        if selected_urls:
            placeholders = ",".join("?" for _ in selected_urls)
            rows = conn.execute(
                f"SELECT briefing FROM games WHERE url IN ({placeholders}) ORDER BY end_time DESC",
                selected_urls,
            ).fetchall()
        else:
            rows = conn.execute(
                "SELECT briefing FROM games ORDER BY end_time DESC LIMIT ?",
                (MAX_STORED_GAMES,),
            ).fetchall()
    sep = "\n\n" + ("#" * 70) + "\n\n"
    payload = sep.join(r[0] for r in rows)
    filename = f"stockfish-briefings-{len(rows)}games.txt"
    return Response(
        payload,
        mimetype="text/plain; charset=utf-8",
        headers={"Content-Disposition": f"attachment; filename={filename}"},
    )


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5050)
EOF
