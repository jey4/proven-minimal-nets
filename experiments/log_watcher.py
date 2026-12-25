#!/usr/bin/env python3
"""CI-only diagnostic: watch kernel-check.log and surface failures as annotations.

Job-log download requires repository admin rights, and failed runs of the
"Kernel-check comparator minimality theorem" step expose no error annotations,
so the failing stage and Lean error text are otherwise invisible. This daemon
is spawned by emit_check_pipeline.py inside that step (GITHUB_ACTIONS only);
it inherits the step's stdout, tails kernel-check.log, and the moment a Lean
`error:` line appears prints `::error::` workflow commands, which GitHub turns
into check-run annotations readable without repository access. A long silence
produces a ::warning:: naming the stage (the per-build timeout is 8 minutes).
"""
import os
import sys
import time

LOG = "kernel-check.log"
POLL = 0.4
WAIT_FOR_LOG = 600                  # seconds to wait for the pipeline to start
MAX_LIFE = 45 * 60
SILENCE_WARNING = 7 * 60 + 30       # just below the 8m per-build timeout
MAX_ERROR_ANNOTATIONS = 4
CONTEXT_BEFORE = 8
CONTEXT_AFTER = 22


def emit(level, title, msg):
    msg = msg.replace("\r", "")
    if len(msg) > 3500:
        msg = msg[:3500]
    try:
        sys.stdout.write("::%s title=%s::%s\n" % (level, title, msg))
        sys.stdout.flush()
    except (BrokenPipeError, OSError, ValueError):
        sys.exit(0)


def main():
    if os.environ.get("GITHUB_ACTIONS") != "true":
        return
    deadline = time.time() + WAIT_FOR_LOG
    while not os.path.exists(LOG):
        if time.time() > deadline:
            return
        time.sleep(POLL)
    with open(LOG, "r", errors="replace") as f:
        started = time.time()
        last_grew = time.time()
        stage = "pipeline start"
        ring = []                    # recent lines, for error context
        n_err = 0
        warned_silence = False
        while True:
            chunk = f.read()
            now = time.time()
            if chunk:
                last_grew = now
                warned_silence = False
                for line in chunk.splitlines():
                    s = line.strip()
                    if not s:
                        continue
                    if any(k in s for k in ("Kernel-checking", "Composing",
                                            "Assembling", "Printing axiom",
                                            "Completed LRAT")):
                        stage = s[:180]
                        ring = []
                        continue
                    ring.append(line[:220])
                    if len(ring) > CONTEXT_BEFORE + 60:
                        del ring[:60]
                    if "error:" in s and n_err < MAX_ERROR_ANNOTATIONS:
                        n_err += 1
                        # let the rest of the error block finish printing
                        time.sleep(2.5)
                        more = [l[:220] for l in f.read().splitlines()[:CONTEXT_AFTER]]
                        # strip '%' from content so it cannot forge encodings,
                        # before joining with literal %0A newlines
                        lines = [l.replace("%", "")
                                 for l in ring[-CONTEXT_BEFORE:] + more]
                        ctx = "%0A".join(lines)
                        emit("error",
                             "DIAG kernel-check error %d at [%s]"
                             % (n_err, stage[:70].replace("%", "")),
                             ctx)
                        ring = []
            elif not warned_silence and now - last_grew > SILENCE_WARNING:
                warned_silence = True
                emit("warning", "DIAG kernel-check silence",
                     "No kernel-check.log output for %d s at stage [%s]; if this run "
                     "failed, this stage likely hit its 8-minute per-build timeout or "
                     "the runner was killed for resources."
                     % (int(now - last_grew), stage[:120].replace("%", "")))
            if n_err >= MAX_ERROR_ANNOTATIONS:
                return
            if now - started > MAX_LIFE:
                return
            time.sleep(POLL)


if __name__ == "__main__":
    try:
        main()
    finally:
        try:
            sys.stdout.flush()
        except Exception:
            pass
