module
import Net.Certs.Tgt2_8_3_Data

-- These are kernel reduction tests across the Data module boundary.
-- If they compile, the imported shared DB unfolds and its lookup works.
example : (Net.cgt2_8_3.db.get 180982).isSome = true := by rfl
example : (Net.cgt2_8_3.db.get 214).isSome = true := by rfl
example : (Net.cgt2_8_3.db.get 213).isSome = true := by rfl
