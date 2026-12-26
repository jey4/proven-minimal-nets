module
/- Composes the block-wise Orig steps for cgt2_4_1 into the full
subsequence fact. Every step theorem is imported by name; the
proof below only rewrites syntactically — the kernel never
reduces the database here. -/
public import Net.CertsLoader
public import Net.Certs.Tgt2_4_1_Data
public import Net.Certs.Tgt2_4_1OrigG00

@[expose] public section

namespace Net

namespace cgt2_4_1

set_option maxHeartbeats 0 in
/- The explicit block chain of `encode 4 1 (gt2 (Nat.div 4 2))`. -/
def b18 : List (List Rup.Clause) := [[[Net.trueLit]]]
def b17 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 15 :: cgt2_4_1.b18
def b16 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 14 :: cgt2_4_1.b17
def b15 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 13 :: cgt2_4_1.b16
def b14 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 12 :: cgt2_4_1.b15
def b13 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 11 :: cgt2_4_1.b14
def b12 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 10 :: cgt2_4_1.b13
def b11 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 9 :: cgt2_4_1.b12
def b10 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 8 :: cgt2_4_1.b11
def b9 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 7 :: cgt2_4_1.b10
def b8 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 6 :: cgt2_4_1.b9
def b7 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 5 :: cgt2_4_1.b8
def b6 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 4 :: cgt2_4_1.b7
def b5 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 3 :: cgt2_4_1.b6
def b4 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 2 :: cgt2_4_1.b5
def b3 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 1 :: cgt2_4_1.b4
def b2 : List (List Rup.Clause) := inputBlock 4 1 (gt2 (Nat.div 4 2)) 0 :: cgt2_4_1.b3
def b1 : List (List Rup.Clause) := outputShape 1 :: cgt2_4_1.b2
def b0 : List (List Rup.Clause) := hiddenShape 4 0 :: cgt2_4_1.b1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem blocks_flatMap :
    cgt2_4_1.b0.flatMap id = encode 4 1 (gt2 (Nat.div 4 2)) := by
  rw [Net.encode_eq_blockChain]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem origBlocks :
    Rup.scanBlocks cgt2_4_1.tab (cgt2_4_1.db.origs []) cgt2_4_1.b0 = none := by
  rw [
    show cgt2_4_1.b0 = hiddenShape 4 0 :: cgt2_4_1.b1 from rfl,
    Rup.scanBlocks_step cgt2_4_1.origStep0,
    show cgt2_4_1.b1 = outputShape 1 :: cgt2_4_1.b2 from rfl,
    Rup.scanBlocks_step cgt2_4_1.origStep1,
    show cgt2_4_1.b2 = inputBlock 4 1 (gt2 (Nat.div 4 2)) 0 :: cgt2_4_1.b3 from rfl,
    Rup.scanBlocks_step cgt2_4_1.origStep2,
    show cgt2_4_1.b3 = inputBlock 4 1 (gt2 (Nat.div 4 2)) 1 :: cgt2_4_1.b4 from rfl,
    Rup.scanBlocks_step cgt2_4_1.origStep3,
    show cgt2_4_1.b4 = inputBlock 4 1 (gt2 (Nat.div 4 2)) 2 :: cgt2_4_1.b5 from rfl,
    Rup.scanBlocks_step cgt2_4_1.origStep4,
    show cgt2_4_1.b5 = inputBlock 4 1 (gt2 (Nat.div 4 2)) 3 :: cgt2_4_1.b6 from rfl,
    Rup.scanBlocks_step cgt2_4_1.origStep5,
    show cgt2_4_1.b6 = inputBlock 4 1 (gt2 (Nat.div 4 2)) 4 :: cgt2_4_1.b7 from rfl,
    Rup.scanBlocks_step cgt2_4_1.origStep6,
    show cgt2_4_1.b7 = inputBlock 4 1 (gt2 (Nat.div 4 2)) 5 :: cgt2_4_1.b8 from rfl,
    Rup.scanBlocks_step cgt2_4_1.origStep7,
    show cgt2_4_1.b8 = inputBlock 4 1 (gt2 (Nat.div 4 2)) 6 :: cgt2_4_1.b9 from rfl,
    Rup.scanBlocks_none cgt2_4_1.origStep8]

theorem orig : Rup.subseq cgt2_4_1.tab (cgt2_4_1.db.origs [])
    (encode 4 1 (gt2 (Nat.div 4 2))) = true :=
  Rup.subseq_of_scanBlocks blocks_flatMap origBlocks

end cgt2_4_1
end Net
