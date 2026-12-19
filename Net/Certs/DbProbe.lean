module
import Net.Certs.Tgt2_8_3_Data

set_option pp.all true in
#print Net.cgt2_8_3.db

set_option pp.all true in
#print Rup.Db.get

-- Kernel reduction probes across the Data module boundary.
example : (Net.cgt2_8_3.db.get 180982).isSome = true := by rfl
example : (Net.cgt2_8_3.db.get 214).isSome = true := by rfl
example : (Net.cgt2_8_3.db.get 213).isSome = true := by rfl
