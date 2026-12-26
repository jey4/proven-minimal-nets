module
/- Assembles the kernel-checked LRAT chunks and the imported subsequence fact
into `cgt2_4_1.unsat : UnsatFor (fun n x => gt2 (Nat.div n 2) x) (4, 1)`. -/
public import Net.Certs.Tgt2_4_1_Data
public import Net.Certs.Tgt2_4_1OrigCompose
public import Net.Certs.Tgt2_4_1_Part000
public import Net.Certs.Tgt2_4_1_Part001

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
assemble_certificate_task gt2 4 1 128
end Net
