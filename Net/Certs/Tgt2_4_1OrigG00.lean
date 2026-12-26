module
/- Orig (subsequence) steps 0..8 for cgt2_4_1: kernel-checked block scans against the shared database. -/
public import Net.CertsLoader
public import Net.Certs.Tgt2_4_1_Data

@[expose] public section

namespace Net

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 0 (hidden 0) 0 to 0

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 1 (output) 0 to 1

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 2 (input 0) 1 to 14

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 3 (input 1) 14 to 34

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 4 (input 2) 34 to 34

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 5 (input 3) 34 to 34

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 6 (input 4) 34 to 34

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 7 (input 5) 34 to 58

set_option maxRecDepth 1000000 in
orig_step_task gt2 4 1 8 (input 6) 58 exhausted

end Net
