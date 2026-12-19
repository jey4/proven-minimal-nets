#!/usr/bin/env python3
"""Generate process-isolated Lean modules matching the actual gt2_8_3 LRAT certificate."""
from pathlib import Path

LIMIT = 64
# The previous CI run stopped while checking this leaf interval. Split that
# interval down to individual LRAT rows so a costly node cannot hide inside a
# large batch; all other intervals retain the normal 64-row batching.
DIAGNOSTIC_WINDOW = (18069, 18122)
DIAGNOSTIC_LIMIT = 1
OUT = Path("Net/Certs")
TASK, N, W = "gt2", 8, 3
CERT = Path("certs") / f"{TASK}_{N}_{W}.txt"


def leaves(lo: int, hi: int):
    intersects_diagnostic = lo < DIAGNOSTIC_WINDOW[1] and hi > DIAGNOSTIC_WINDOW[0]
    limit = DIAGNOSTIC_LIMIT if intersects_diagnostic else LIMIT
    if hi - lo <= limit:
        yield lo, hi
        return
    mid = (lo + hi) // 2
    yield from leaves(lo, mid)
    yield from leaves(mid + 1, hi)


# Count parsed LRAT rows from the certificate produced in this same CI run.
# Never hard-code this: CaDiCaL output can change between certificate generations.
rows = [
    line for line in CERT.read_text().splitlines()
    if len(line.split(";")) == 3
]
row_count = len(rows)
if row_count == 0:
    raise SystemExit(f"no LRAT rows found in {CERT}")

ranges = list(leaves(0, row_count))
OUT.mkdir(parents=True, exist_ok=True)

for i, (lo, hi) in enumerate(ranges):
    name = f"Tgt2_8_3_Part{i:03d}"
    content = f"""module
public import Net.Certs.Tgt2_8_3_Data

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
check_certificate_chunk_task gt2 8 3 {lo} {hi}
end Net
"""
    (OUT / f"{name}.lean").write_text(content)

imports = "\n".join(
    f"public import Net.Certs.Tgt2_8_3_Part{i:03d}"
    for i in range(len(ranges))
)
assembly = f"""module
public import Net.Certs.Tgt2_8_3_Data
{imports}

@[expose] public section

-- The fragments already kernel-check every LRAT leaf. The remaining separator
-- checks and theorem assembly are a single deterministic kernel conversion.
-- Disable the heartbeat ceiling here: the previous 200k limit failed at the
-- final theorem boundary, and a 5M ceiling still makes the result depend on
-- the size of this generated certificate rather than kernel soundness.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
assemble_certificate_task gt2 8 3 {LIMIT}
end Net
"""
(OUT / "Tgt2_8_3_Assemble.lean").write_text(assembly)
print(
    f"Generated {len(ranges)} independent LRAT chunk modules "
    f"for {row_count} certificate rows (limit {LIMIT}; "
    f"diagnostic rows {DIAGNOSTIC_WINDOW[0]}..{DIAGNOSTIC_WINDOW[1]-1} "
    f"split to {DIAGNOSTIC_LIMIT})."
)
for i, (lo, hi) in enumerate(ranges):
    if lo < DIAGNOSTIC_WINDOW[1] and hi > DIAGNOSTIC_WINDOW[0]:
        print(f"diagnostic Part{i:03d}: rows [{lo}, {hi})")
