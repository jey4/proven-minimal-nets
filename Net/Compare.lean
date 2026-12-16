module
/-
Width-minimality for two "new math" tasks beyond parity, each on 2-bit and 3-bit operands
(`n = 4, 6` total input bits): `gt2 k` ("`a > b`" for two `k`-bit numbers `a, b`, packed into
the low/high halves of `n = 2k` input bits) and `sumHighBit k` (the carry/high bit of `a + b`).
Both were explored first by raw SAT search (no certificates) over `w = 1, …`: for `k = 2, 3` the
pattern `w_min = k` held; for `k = 4` it already broke (`w_min > 6`, not yet pinned down exactly
-- left as future work, flagged to check against the comparator/threshold-circuit-size
literature before calling any number final, per the project's own standing policy on that).

The existence witnesses below are not hand-derived: they are the literal SAT models CaDiCaL
found for `w = w_min`, decoded back into concrete ternary weights and integer thresholds
(`train/decode_net.py`) and checked in Python against all `2^n` inputs before being transcribed
here, then re-checked independently by Lean's own `decide`.
-/
public import Net.Core
public import Net.CertsLoader
public import Net.Encode
public import Net.Main
public import Net.Certs.Tgt2_4_1
public import Net.Certs.Tsumhigh_4_1
public import Net.Certs.Tgt2_6_1
public import Net.Certs.Tgt2_6_2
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

end Net
