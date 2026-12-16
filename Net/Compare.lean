module
/-
Exact width-minimality results for two threshold-network tasks beyond parity:
* unsigned comparison `a > b` on 2-bit and 3-bit operands (`n = 4, 6`);
* the carry/high bit of `a + b` on 2-bit and 3-bit operands (`n = 4, 6`);
* unsigned comparison on 4-bit operands (`n = 8`).

For the 4-bit comparator, a width-4 network is given explicitly below. Its behavior is
checked by Lean's `decide` over all 256 inputs. The lower bound (no network of width at most 3)
is derived from LRAT certificates generated from the original, symmetry-free CNF encodings
and checked by the Lean kernel. The SAT solver is used only to discover the witness and
produce a refutation certificate; it is not trusted for the theorem.

The witnesses were decoded from CaDiCaL models (`train/decode_net.py`), exhaustively checked
by the Python validator, transcribed as concrete ternary-weight networks, and then checked
independently in Lean.
-/
public import Net.Core
public import Net.CertsLoader
public import Net.Encode
public import Net.Main
public import Net.Certs.Tgt2_4_1
public import Net.Certs.Tsumhigh_4_1
public import Net.Certs.Tgt2_6_1
public import Net.Certs.Tgt2_6_2
public import Net.Certs.Tgt2_8_1
public import Net.Certs.Tgt2_8_2
public import Net.Certs.Tgt2_8_3
public import Net.Certs.Tsumhigh_6_1
public import Net.Certs.Tsumhigh_6_2


@[expose] public section

namespace Net

/-- Generalization of `no_net_le_width` to any task function (not just `parity`), using the
generic `UnsatFor` certificate fact and the already-generic `encode_sat`/`padNet_computes`. -/
theorem no_net_le_width_for {n w : Nat} (f : Nat → Nat → Bool) (h : UnsatFor f (n, w))
    (hn : n ≤ 8) (hw : w ≤ 8) :
    ∀ w' ≤ w, ∀ net : Network n w', ¬ net.Computes (f n) := by
  intro w' hw' net hc
  have hc2 : (padNet net hw').Computes (f n) := padNet_computes net hw' (f n) hc
  have hsat := encode_sat (padNet net hw') hn hw (f n) hc2
  exact h (τOf (padNet net hw')) hsat

/-! ### `a > b` on 2-bit operands (`n = 4`): minimal width is 2

SAT-found weights: hidden 0: `w=[-1,-1,1,1] theta=0`; hidden 1: `w=[0,-1,-1,1] theta=-1`;
output: `w=[-1,-1] theta=-1`. -/

def gt2Net4_2 : Network 4 2 where
  hidden := fun j =>
    if j = 0 then ⟨fun i => if i = 0 then -1 else if i = 1 then -1 else if i = 2 then 1
        else if i = 3 then 1 else 0, by decide, 0⟩
    else ⟨fun i => if i = 1 then -1 else if i = 2 then -1 else if i = 3 then 1 else 0,
        by decide, -1⟩
  output := ⟨fun j => if j = 0 then -1 else -1, by decide, -1⟩

theorem gt2Net4_2_computes : gt2Net4_2.Computes (fun x => gt2 2 x) := by
  unfold Network.Computes
  decide

theorem no_net_le1_gt2_4 : ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => gt2 2 x) :=
  no_net_le_width_for (fun n x => gt2 (n / 2) x) cgt2_4_1.unsat (by norm_num) (by norm_num)

theorem gt2_4_min_width_proof :
    (∃ net : Network 4 2, net.Computes (fun x => gt2 2 x)) ∧
      ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => gt2 2 x) :=
  ⟨⟨gt2Net4_2, gt2Net4_2_computes⟩, no_net_le1_gt2_4⟩

/-! ### High (carry) bit of `a + b` on 2-bit operands (`n = 4`): minimal width is 2

SAT-found weights: hidden 0: `w=[0,1,0,1] theta=2`; hidden 1: `w=[1,1,1,1] theta=3`;
output: `w=[1,1] theta=1`. -/

def sumhighNet4_2 : Network 4 2 where
  hidden := fun j =>
    if j = 0 then ⟨fun i => if i = 1 then 1 else if i = 3 then 1 else 0, by decide, 2⟩
    else ⟨fun i => if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 then 1 else 0, by decide, 3⟩
  output := ⟨fun _ => 1, by decide, 1⟩

theorem sumhighNet4_2_computes : sumhighNet4_2.Computes (fun x => sumHighBit 2 x) := by
  unfold Network.Computes
  decide

theorem no_net_le1_sumhigh_4 :
    ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => sumHighBit 2 x) :=
  no_net_le_width_for (fun n x => sumHighBit (n / 2) x) csumhigh_4_1.unsat
    (by norm_num) (by norm_num)

theorem sumhigh_4_min_width_proof :
    (∃ net : Network 4 2, net.Computes (fun x => sumHighBit 2 x)) ∧
      ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => sumHighBit 2 x) :=
  ⟨⟨sumhighNet4_2, sumhighNet4_2_computes⟩, no_net_le1_sumhigh_4⟩

/-! ### `a > b` on 3-bit operands (`n = 6`): minimal width is 3

SAT-found weights: hidden 0: `w=[0,1,1,0,0,-1] theta=1`; hidden 1: `w=[1,0,-1,-1,0,1] theta=1`;
hidden 2: `w=[0,0,-1,0,1,1] theta=1`; output: `w=[1,1,-1] theta=1`. -/

def gt2Net6_3 : Network 6 3 where
  hidden := fun j =>
    if j = 0 then
      ⟨fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 5 then -1 else 0, by decide, 1⟩
    else if j = 1 then
      ⟨fun i => if i = 0 then 1 else if i = 2 then -1 else if i = 3 then -1
          else if i = 5 then 1 else 0, by decide, 1⟩
    else
      ⟨fun i => if i = 2 then -1 else if i = 4 then 1 else if i = 5 then 1 else 0, by decide, 1⟩
  output := ⟨fun j => if j = 2 then -1 else 1, by decide, 1⟩

theorem gt2Net6_3_computes : gt2Net6_3.Computes (fun x => gt2 3 x) := by
  unfold Network.Computes
  decide

theorem no_net_le2_gt2_6 : ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => gt2 3 x) :=
  no_net_le_width_for (fun n x => gt2 (n / 2) x) cgt2_6_2.unsat (by norm_num) (by norm_num)

theorem gt2_6_min_width_proof :
    (∃ net : Network 6 3, net.Computes (fun x => gt2 3 x)) ∧
      ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => gt2 3 x) :=
  ⟨⟨gt2Net6_3, gt2Net6_3_computes⟩, no_net_le2_gt2_6⟩

/-! ### High (carry) bit of `a + b` on 3-bit operands (`n = 6`): minimal width is 3

SAT-found weights: hidden 0: `w=[0,0,1,0,1,1] theta=2`; hidden 1: `w=[-1,1,0,-1,1,0] theta=0`;
hidden 2: `w=[0,-1,-1,0,0,-1] theta=-1`; output: `w=[1,-1,-1] theta=0`. -/

def sumhighNet6_3 : Network 6 3 where
  hidden := fun j =>
    if j = 0 then
      ⟨fun i => if i = 2 then 1 else if i = 4 then 1 else if i = 5 then 1 else 0, by decide, 2⟩
    else if j = 1 then
      ⟨fun i => if i = 0 then -1 else if i = 1 then 1 else if i = 3 then -1
          else if i = 4 then 1 else 0, by decide, 0⟩
    else
      ⟨fun i => if i = 1 then -1 else if i = 2 then -1 else if i = 5 then -1 else 0,
        by decide, -1⟩
  output := ⟨fun j => if j = 0 then 1 else -1, by decide, 0⟩

theorem sumhighNet6_3_computes : sumhighNet6_3.Computes (fun x => sumHighBit 3 x) := by
  unfold Network.Computes
  decide

theorem no_net_le2_sumhigh_6 :
    ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => sumHighBit 3 x) :=
  no_net_le_width_for (fun n x => sumHighBit (n / 2) x) csumhigh_6_2.unsat
    (by norm_num) (by norm_num)

theorem sumhigh_6_min_width_proof :
    (∃ net : Network 6 3, net.Computes (fun x => sumHighBit 3 x)) ∧
      ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => sumHighBit 3 x) :=
  ⟨⟨sumhighNet6_3, sumhighNet6_3_computes⟩, no_net_le2_sumhigh_6⟩

/-! ### `a > b` on 4-bit operands (`n = 8`): candidate minimal width is 4

The SAT witness is checked exhaustively in the experiment workflow; the lower bound is
kernel-certified from LRAT certificates for widths 1, 2, and 3. -/

def gt2Net8_4 : Network 8 4 where
  hidden := fun j =>
    if j = 0 then
      ⟨fun i => if i = 3 then 1 else if i = 6 then -1 else if i = 7 then -1 else 0,
        by decide, 0⟩
    else if j = 1 then
      ⟨fun i => if i = 2 then -1 else if i = 3 then -1 else if i = 7 then 1 else 0,
        by decide, 0⟩
    else if j = 2 then
      ⟨fun i => if i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 6 then 1
        else if i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 7 then -1 else 0,
        by decide, -1⟩
    else
      ⟨fun i => if i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 6 then 1
        else if i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 7 then -1 else 0,
        by decide, 1⟩
  output := ⟨fun j => if j = 0 ∨ j = 3 then 1 else -1, by decide, 0⟩

theorem gt2Net8_4_computes : gt2Net8_4.Computes (fun x => gt2 4 x) := by
  unfold Network.Computes
  decide

theorem no_net_le3_gt2_8 : ∀ w' ≤ 3, ∀ net : Network 8 w', ¬ net.Computes (fun x => gt2 4 x) :=
  no_net_le_width_for (fun n x => gt2 (n / 2) x) cgt2_8_3.unsat (by norm_num) (by norm_num)

theorem gt2_8_min_width_proof :
    (∃ net : Network 8 4, net.Computes (fun x => gt2 4 x)) ∧
      ∀ w' ≤ 3, ∀ net : Network 8 w', ¬ net.Computes (fun x => gt2 4 x) :=
  ⟨⟨gt2Net8_4, gt2Net8_4_computes⟩, no_net_le3_gt2_8⟩


end Net
