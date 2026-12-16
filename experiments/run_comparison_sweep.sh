#!/usr/bin/env bash
# Exploratory width sweep for a > b on two k-bit operands.
# SAT/UNSAT here is a search result only; publishable lower bounds require
# LRAT certificates checked against the ORIGINAL, symmetry-free CNF in Lean.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

K_MIN="${K_MIN:-1}"
K_MAX="${K_MAX:-4}"
MAX_WIDTH="${MAX_WIDTH:-8}"
TIME_LIMIT="${TIME_LIMIT:-3600}"
CADICAL="${CADICAL:-cadical}"
OUT_DIR="experiments/results"
mkdir -p "$OUT_DIR"

command -v lake >/dev/null || { echo "lake not found" >&2; exit 2; }
command -v python3 >/dev/null || { echo "python3 not found" >&2; exit 2; }
command -v "$CADICAL" >/dev/null || { echo "CaDiCaL not found: $CADICAL" >&2; exit 2; }

CSV="$OUT_DIR/comparison_width_sweep.csv"
if [[ ! -f "$CSV" ]]; then
  echo "operand_bits,input_bits,width,status,exit_code,seconds,cnf,log" > "$CSV"
fi

for ((k=K_MIN; k<=K_MAX; k++)); do
  n=$((2*k))
  if (( n > 8 )); then
    echo "Stopping: current injective SAT encoding is certified only for total input width n <= 8." >&2
    exit 2
  fi

  widths=()
  for ((w=1; w<=MAX_WIDTH; w++)); do widths+=("$w"); done
  echo "=== comparison: k=$k-bit operands, n=$n input bits ==="
  lake exe export gt2 "$n" "${widths[@]}"

  for ((w=1; w<=MAX_WIDTH; w++)); do
    name="gt2_${n}_${w}"
    python3 train/symbreak.py "$name" "$n" "$w"
    cnf="cnf/${name}_sb.cnf"
    log="$OUT_DIR/${name}.log"
    start=$SECONDS
    set +e
    timeout --signal=TERM --kill-after=30 "${TIME_LIMIT}s" "$CADICAL" -q -n "$cnf" > "$log" 2>&1
    rc=$?
    set -e
    elapsed=$((SECONDS-start))

    case "$rc" in
      10) status="SAT" ;;
      20) status="UNSAT" ;;
      124|137) status="TIMEOUT" ;;
      *) status="UNKNOWN" ;;
    esac

    printf '%s,%s,%s,%s,%s,%s,%s,%s\n' "$k" "$n" "$w" "$status" "$rc" "$elapsed" "$cnf" "$log" >> "$CSV"
    echo "k=$k n=$n w=$w: $status (exit=$rc, ${elapsed}s)"

    # Width is monotone under padding, so the first SAT width is the candidate minimum.
    # Still independently decode and exhaustively validate its witness before claiming it.
    if [[ "$status" == "SAT" ]]; then
      # CaDiCaL's SAT assignment is retained in the log; decode and exhaustively
      # validate it against the exact Lean network semantics before accepting it.
      cp "$log" "/tmp/${name}.sol"
      witness="$OUT_DIR/${name}.json"
      python3 train/decode_net.py "$name" "$n" "$w" --json > "$witness"
      python3 train/validate_witness.py "$witness" --task gt2
      echo "Validated candidate witness saved to $witness"
      break
    fi
    if [[ "$status" == "TIMEOUT" || "$status" == "UNKNOWN" ]]; then
      echo "Search unresolved at k=$k, w=$w; not a lower-bound result." >&2
      break
    fi
  done
done

echo "Exploratory results written to $CSV"
