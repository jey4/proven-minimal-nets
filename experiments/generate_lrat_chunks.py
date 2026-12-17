#!/usr/bin/env python3
"""Generate process-isolated Lean modules for the gt2_8_3 LRAT certificate."""
from pathlib import Path

ROWS = 14795
LIMIT = 128
OUT = Path("Net/Certs")
TASK, N, W = "gt2", 8, 3

def leaves(lo: int, hi: int):
    if hi - lo <= LIMIT:
        yield lo, hi
        return
    mid = (lo + hi) // 2
    yield from leaves(lo, mid)
    yield from leaves(mid + 1, hi)

ranges = list(leaves(0, ROWS))
if len(ranges) != 128:
    raise SystemExit(f"expected 128 leaves, got {len(ranges)}")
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
print(f"Generated {len(ranges)} independent LRAT chunk modules.")
