#!/usr/bin/env python3
"""Generate process-isolated Lean modules matching the actual gt2_8_3 LRAT certificate."""
from pathlib import Path
import hashlib

# Keep each independently compiled expression bounded. The full LRAT database
# is now shared through one declaration in the data module, not duplicated
# into every fragment.
LIMIT = 64
OUT = Path("Net/Certs")
TASK, N, W = "gt2", 8, 3
CERT = Path("certs") / f"{TASK}_{N}_{W}.txt"


def leaves(lo: int, hi: int):
    if hi - lo <= LIMIT:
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

# The Data module executes a meta command that reads the certificate at
# elaboration time. Lake does not track that external file as a dependency,
# so a restored .olean can otherwise embed a database from an older LRAT run.
# Put the certificate digest in the Lean source so every regenerated database
# necessarily invalidates the cached Data.olean.
cert_sha256 = hashlib.sha256(CERT.read_bytes()).hexdigest()
data_content = f\"\"\"module
-- Certificate SHA-256: {cert_sha256}
public import Net.CertsLoader

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
load_certificate_data_task gt2 8 3
end Net
\"\"\"
(OUT / "Tgt2_8_3_Data.lean").write_text(data_content)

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
    f"for {row_count} certificate rows (max leaf size {LIMIT})."
)
