module
/-
The final soundness theorem: if a concrete `net : Network n w` computes `f` exactly, then the
assignment built from `net`'s weights satisfies every clause of `encode n w f`. Combined with
the kernel-checked `Unsat` facts from `Certs.lean`, this gives `no_smaller`.

Only `n ≤ 8, w ≤ 8` are supported (comfortably past every instance actually needed so far --
parity n = 3..5 and the comparator/adder tasks on n = 4, 6 -- with headroom for n up to 16, e.g.
4-bit-operand comparator tasks): this keeps every `Idx` field `< 256`, `vid`'s digit base
(`Net/Encode.lean`), which is what `keyOf_inj` needs.
-/
public import Net.HiddenSound
public import Net.OutputSound
public import Net.ShapeSound
public import Net.Lookup


@[expose] public section

namespace Net

open Rup (Clause)

/-- Every `Idx` whose key could appear in `encode n w f`, for `n ≤ 8, w ≤ 8`. -/
def allIdx (n w : Nat) : List Idx :=
  ((List.range w).flatMap fun j => (List.range n).map fun i => Idx.P j i) ++
  ((List.range w).flatMap fun j => (List.range n).map fun i => Idx.Q j i) ++
  ((List.range w).flatMap fun j => (List.range (2 * n + 2)).map fun t => Idx.T j t) ++
  (List.range w).map Idx.Po ++
  (List.range w).map Idx.Qo ++
  (List.range (2 * w + 2)).map Idx.To ++
  ((List.range w).flatMap fun j => (List.range (2 ^ n)).flatMap fun x =>
    (List.range (2 * n + 1)).flatMap fun i => (List.range (2 * n + 1)).map fun c => Idx.C j x i c) ++
  ((List.range w).flatMap fun j => (List.range (2 ^ n)).map fun x => Idx.U j x) ++
  ((List.range w).flatMap fun j => (List.range (2 ^ n)).map fun x => Idx.V j x) ++
  ((List.range w).flatMap fun j => (List.range (2 ^ n)).map fun x => Idx.A j x) ++
  ((List.range (2 ^ n)).flatMap fun x =>
    (List.range (2 * w + 1)).flatMap fun i => (List.range (2 * w + 1)).map fun c => Idx.D x i c) ++
  (List.range (2 ^ n)).map Idx.Bx

theorem Idx.bounded_of_le5 (n w : Nat) (hn : n ≤ 8) (hw : w ≤ 8) :
    ∀ idx ∈ allIdx n w, Idx.bounded idx := by
  have h32 : 2 ^ n ≤ 256 := by
    calc 2 ^ n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hn
    _ = 256 := by norm_num
  intro idx hidx
  unfold allIdx at hidx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hidx
  rcases hidx with
    ((((((((((⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, i, hi, rfl⟩) | ⟨j, hj, t, ht, rfl⟩) |
    ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨t, ht, rfl⟩) |
    ⟨j, hj, x, hx, i, hi, c, hc, rfl⟩) | ⟨j, hj, x, hx, rfl⟩) | ⟨j, hj, x, hx, rfl⟩) |
    ⟨j, hj, x, hx, rfl⟩) | ⟨x, hx, i, hi, c, hc, rfl⟩) | ⟨x, hx, rfl⟩ <;>
    simp only [Idx.bounded] <;> omega

theorem mem_P (n w j i : Nat) (hj : j < w) (hi : i < n) : Idx.P j i ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inl (⟨j, hj, i, hi, rfl⟩)))))))))))

theorem mem_Q (n w j i : Nat) (hj : j < w) (hi : i < n) : Idx.Q j i ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inr ⟨j, hj, i, hi, rfl⟩))))))))))

theorem mem_T (n w j t : Nat) (hj : j < w) (ht : t < 2 * n + 2) : Idx.T j t ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inr ⟨j, hj, t, ht, rfl⟩)))))))))

theorem mem_Po (n w j : Nat) (hj : j < w) : Idx.Po j ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inr ⟨j, hj, rfl⟩))))))))

theorem mem_Qo (n w j : Nat) (hj : j < w) : Idx.Qo j ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inr ⟨j, hj, rfl⟩)))))))

theorem mem_To (n w t : Nat) (ht : t < 2 * w + 2) : Idx.To t ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inr ⟨t, ht, rfl⟩))))))

theorem mem_C (n w j x i c : Nat) (hj : j < w) (hx : x < 2 ^ n) (hi : i < 2 * n + 1)
    (hc : c < 2 * n + 1) : Idx.C j x i c ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inr ⟨j, hj, x, hx, i, hi, c, hc, rfl⟩)))))

theorem mem_U (n w j x : Nat) (hj : j < w) (hx : x < 2 ^ n) : Idx.U j x ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, x, hx, rfl⟩))))

theorem mem_V (n w j x : Nat) (hj : j < w) (hx : x < 2 ^ n) : Idx.V j x ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, x, hx, rfl⟩)))

theorem mem_A (n w j x : Nat) (hj : j < w) (hx : x < 2 ^ n) : Idx.A j x ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨j, hj, x, hx, rfl⟩))

theorem mem_D (n w x i c : Nat) (hx : x < 2 ^ n) (hi : i < 2 * w + 1) (hc : c < 2 * w + 1) :
    Idx.D x i c ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨x, hx, i, hi, c, hc, rfl⟩)

theorem mem_Bx (n w x : Nat) (hx : x < 2 ^ n) : Idx.Bx x ∈ allIdx n w := by
  unfold allIdx
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inr ⟨x, hx, rfl⟩

/-- The hidden neuron's activation, computed directly from the net (no `τ` involved). -/
def aval {n w : Nat} (net : Network n w) (x j : Nat) : Bool := (net.hidden j).eval (fromBits x)

/-- `theta` clamped to `[-k, k+1]`, matching `Neuron.eval_clamp`. -/
def clampTheta (k : Nat) (theta : Int) : Int := max (-(k : Int)) (min ((k : Int) + 1) theta)

/-- The value every `Idx` family should take, built directly and non-circularly from a
concrete network (`aval` needs no `U`/`V`/`D`, so there is no real recursion here). -/
def valOf {n w : Nat} (net : Network n w) : Idx → Bool
  | .P j i => decide ((net.hidden j).w i = 1)
  | .Q j i => decide ((net.hidden j).w i = -1)
  | .T j t => decide ((t : Int) - (n : Int) ≤ clampTheta n (net.hidden j).theta)
  | .Po j => decide (net.output.w j = 1)
  | .Qo j => decide (net.output.w j = -1)
  | .To t => decide ((t : Int) - (w : Int) ≤ clampTheta w net.output.theta)
  | .C j x i c => decide (c ≤ genCount (net.hidden j).w (activeList n x) i)
  | .U j x => decide (net.output.w j = 1) && aval net x j
  | .V j x => decide (net.output.w j = -1) && aval net x j
  | .A j x => aval net x j
  | .D x i c => decide (c ≤ genCount (fun j => if aval net x j then net.output.w j else 0)
      (List.range w) i)
  | .Bx x => net.output.eval (fun j => aval net x j)

/-- The assignment: look `v` up in the (keyOf, valOf)-table built from every relevant `Idx`. -/
def τOf {n w : Nat} (net : Network n w) : Nat → Bool := fun v =>
  if v = 0 then true
  else ((allIdx n w).map (fun i => (keyOf i, valOf net i))).lookup v |>.getD false

theorem τOf_zero {n w : Nat} (net : Network n w) : τOf net 0 = true := by unfold τOf; simp

theorem keyOf_ne_zero (idx : Idx) : keyOf idx ≠ 0 := by
  cases idx <;> simp [keyOf, vid]

/-- If every element of a list maps to a nonempty list under `f`, and the flatMap is empty,
the original list is empty. -/
theorem flatMap_eq_nil_of_ne {l : List Nat} {f : Nat → List Nat} (hf : ∀ a, f a ≠ []) :
    l.flatMap f = [] → l = [] := by
  intro h
  rcases l with _ | ⟨hd, tl⟩
  · rfl
  · exfalso
    simp only [List.flatMap_cons] at h
    rcases hfl : f hd with _ | _
    · exact hf hd hfl
    · rw [hfl] at h; simp at h

theorem lits_length_eq (active : List Nat) (keyP keyQ : Nat → Nat) :
    (active.flatMap (fun i => [pos (keyP i), nlit (keyQ i)])).length = 2 * active.length := by
  have := flatMap_take_length (fun i => [pos (keyP i), nlit (keyQ i)]) (fun _ => rfl)
    active active.length (le_refl _)
  rwa [List.take_length] at this

theorem τOf_eq {n w : Nat} (net : Network n w) (hn : n ≤ 8) (hw : w ≤ 8) (idx : Idx)
    (hidx : idx ∈ allIdx n w) : τOf net (keyOf idx) = valOf net idx := by
  unfold τOf
  rw [if_neg (keyOf_ne_zero idx)]
  rw [lookup_map_eq keyOf (valOf net) (allIdx n w)
    (fun x hx y hy hxy => keyOf_inj x y (Idx.bounded_of_le5 n w hn hw x hx)
      (Idx.bounded_of_le5 n w hn hw y hy) hxy) hidx]
  rfl

/-- Every clause of `hiddenActivation n j x` is satisfied by `τOf net`. -/
theorem hiddenActivation_sat {n w : Nat} (net : Network n w) (hn : n ≤ 8) (hw' : w ≤ 8)
    (j x : Nat) (hj : j < w) (hx : x < 2 ^ n) :
    ∀ cl ∈ hiddenActivation n j x, Rup.Sat (τOf net) cl := by
  have h0 : τOf net 0 = true := τOf_zero net
  unfold hiddenActivation
  set active := (List.range n).filter fun i => (x >>> i) &&& 1 = 1 with hactive
  set lits := active.flatMap fun i => [pos (vid 0 [j, i]), nlit (vid 1 [j, i])] with hlitsdef
  set thetaVal : Int := clampTheta n (net.hidden j).theta with hthetaVal
  have hactive_eq : active = activeList n x := rfl
  have hNactive_le : active.length ≤ n := by
    rw [hactive]
    have := List.length_filter_le (fun i => decide (x >>> i &&& 1 = 1)) (List.range n)
    simpa using this
  have hlen : lits.length = 2 * active.length := lits_length_eq active _ _
  by_cases hle : lits = []
  · rw [if_pos hle]
    have hal : active = [] := flatMap_eq_nil_of_ne (fun a => by simp) hle
    intro cl hcl
    refine hiddenActivation_empty_sat (τOf net) (vid 9 [j, x]) (vid 2 [j, n + 1]) thetaVal ?_ ?_
      cl hcl
    · have hA := τOf_eq net hn hw' (.A j x) (mem_A n w j x hj hx)
      simp only [keyOf] at hA
      rw [hA]
      show aval net x j = decide (thetaVal ≤ 0)
      unfold aval
      have hal2 : activeList n x = [] := by rw [← hactive_eq]; exact hal
      rw [Neuron.eval_clamp, sum_eq_active, hal2]
      simp only [List.map_nil, List.sum_nil, hthetaVal, clampTheta]
    · have hT := τOf_eq net hn hw' (.T j (n + 1)) (mem_T n w j (n + 1) hj (by omega))
      simp only [keyOf] at hT
      rw [hT]
      show decide (((n + 1 : Nat) : Int) - (n : Int) ≤ thetaVal) = decide (1 ≤ thetaVal)
      rw [decide_eq_decide]
      constructor <;> intro h <;> omega
  · rw [if_neg hle]
    intro cl hcl
    have hP : ∀ i ∈ active, τOf net (vid 0 [j, i]) = decide ((net.hidden j).w i = 1) := by
      intro i hi
      have hin : i < n := (mem_activeList.mp (hactive_eq ▸ hi)).1
      have := τOf_eq net hn hw' (.P j i) (mem_P n w j i hj hin)
      simp only [keyOf] at this
      rw [this]; rfl
    have hQ : ∀ i ∈ active, τOf net (vid 1 [j, i]) = decide ((net.hidden j).w i = -1) := by
      intro i hi
      have hin : i < n := (mem_activeList.mp (hactive_eq ▸ hi)).1
      have := τOf_eq net hn hw' (.Q j i) (mem_Q n w j i hj hin)
      simp only [keyOf] at this
      rw [this]; rfl
    have hcnt : ∀ i ≤ 2 * active.length,
        cnt (τOf net) lits i = genCount (net.hidden j).w active i :=
      cnt_litsOfKeys (τOf net) (net.hidden j).w _ _ active hP hQ
    have hwire : ∀ i, 1 ≤ i → i ≤ lits.length → ∀ c, 1 ≤ c → c ≤ i →
        τOf net (vid 6 [j, x, i, c]) = decide (c ≤ cnt (τOf net) lits i) := by
      intro i hi1 hile c hc1 hci
      have hiB : i < 2 * n + 1 := by omega
      have hcB : c < 2 * n + 1 := by omega
      have hC := τOf_eq net hn hw' (.C j x i c) (mem_C n w j x i c hj hx hiB hcB)
      simp only [keyOf] at hC
      rw [hC]
      show decide (c ≤ genCount (net.hidden j).w active i) = _
      rw [hcnt i (by omega)]
    have hTheta : ∀ tt < 2 * n + 2,
        τOf net (vid 2 [j, tt]) = decide ((tt : Int) - n ≤ thetaVal) := by
      intro tt htt
      have hT := τOf_eq net hn hw' (.T j tt) (mem_T n w j tt hj htt)
      simp only [keyOf] at hT
      rw [hT]; rfl
    have hwsum : ∀ i ∈ active, (net.hidden j).w i = -1 ∨ (net.hidden j).w i = 0 ∨
        (net.hidden j).w i = 1 :=
      fun i hi => (net.hidden j).hw i (mem_activeList.mp (hactive_eq ▸ hi)).1
    have hreal : ∑ i ∈ Finset.range n, (net.hidden j).w i * (if (fromBits x) i then (1 : Int) else 0)
        = (active.map (net.hidden j).w).sum := by
      rw [sum_eq_active]; rfl
    have hgenc : (genCount (net.hidden j).w active (2 * active.length) : Int) =
        (active.map (net.hidden j).w).sum + active.length :=
      hiddenCount_eq_sum (net.hidden j).w active hwsum
    have hcntfull : cnt (τOf net) lits lits.length = genCount (net.hidden j).w active lits.length :=
      hcnt lits.length (by omega)
    have hAct : τOf net (vid 9 [j, x]) =
        decide (thetaVal ≤ (cnt (τOf net) lits lits.length : Int) -
          (lits.length / 2 : Nat)) := by
      have hA := τOf_eq net hn hw' (.A j x) (mem_A n w j x hj hx)
      simp only [keyOf] at hA
      rw [hA]
      show aval net x j = _
      unfold aval
      rw [Neuron.eval_clamp, hreal, hcntfull, hlen,
        show (2 * active.length) / 2 = active.length from by omega, hgenc]
      have : ((active.map (net.hidden j).w).sum + (active.length : Int)) -
          (active.length : Int) = (active.map (net.hidden j).w).sum := by ring
      rw [this]
      simp only [hthetaVal, clampTheta]
    have hNtot : lits.length ≤ 2 * n := by rw [hlen]; omega
    exact activation_sat lits n (fun t => vid 2 [j, t]) (vid 9 [j, x])
      (fun i c => vid 6 [j, x, i, c]) (τOf net) h0 thetaVal hwire hTheta hAct hNtot cl hcl

/-- Every clause of `outputActivation w x fx` is satisfied by `τOf net`, given `fx` is what the
network actually outputs on `x`. -/
theorem outputActivation_sat {n w : Nat} (net : Network n w) (hn : n ≤ 8) (hw' : w ≤ 8)
    (x : Nat) (hx : x < 2 ^ n) (fx : Bool) (hfx : net.eval (fromBits x) = fx) :
    ∀ cl ∈ outputActivation w x fx, Rup.Sat (τOf net) cl := by
  have h0 : τOf net 0 = true := τOf_zero net
  unfold outputActivation
  set a : Nat → Bool := fun j => aval net x j with hadef
  set w' : Nat → Int := fun j => if a j then net.output.w j else 0 with hw'def
  intro cl hcl
  simp only [List.mem_append] at hcl
  rcases hcl with (haux | hcore) | hb
  · -- the AND-gate clauses
    simp only [List.mem_flatMap, List.mem_append] at haux
    obtain ⟨j, hj, hcl⟩ := haux
    have hjw : j < w := List.mem_range.mp hj
    have hUeq : τOf net (vid 7 [j, x]) = (τOf net (vid 3 [j]) && τOf net (vid 9 [j, x])) := by
      have hU := τOf_eq net hn hw' (.U j x) (mem_U n w j x hjw hx)
      simp only [keyOf] at hU
      have hPo := τOf_eq net hn hw' (.Po j) (mem_Po n w j hjw)
      simp only [keyOf] at hPo
      have hA := τOf_eq net hn hw' (.A j x) (mem_A n w j x hjw hx)
      simp only [keyOf] at hA
      rw [hU, hPo, hA]; rfl
    have hVeq : τOf net (vid 8 [j, x]) = (τOf net (vid 4 [j]) && τOf net (vid 9 [j, x])) := by
      have hV := τOf_eq net hn hw' (.V j x) (mem_V n w j x hjw hx)
      simp only [keyOf] at hV
      have hQo := τOf_eq net hn hw' (.Qo j) (mem_Qo n w j hjw)
      simp only [keyOf] at hQo
      have hA := τOf_eq net hn hw' (.A j x) (mem_A n w j x hjw hx)
      simp only [keyOf] at hA
      rw [hV, hQo, hA]; rfl
    rcases hcl with hcl | hcl
    · exact andGate_sat (τOf net) (vid 7 [j, x]) (vid 3 [j]) (vid 9 [j, x]) hUeq cl hcl
    · exact andGate_sat (τOf net) (vid 8 [j, x]) (vid 4 [j]) (vid 9 [j, x]) hVeq cl hcl
  · -- the output activation-encoding clauses
    set lits := (List.range w).flatMap fun j =>
      [pos (vid 7 [j, x]), nlit (vid 8 [j, x])] with hlitsdef
    set thetaVal : Int := clampTheta w net.output.theta with hthetaVal
    have hlen : lits.length = 2 * (List.range w).length := lits_length_eq (List.range w) _ _
    have hlenw : lits.length = 2 * w := by rw [hlen, List.length_range]
    have hU : ∀ j ∈ List.range w, τOf net (vid 7 [j, x]) = decide (w' j = 1) := by
      intro j hj
      have hjw : j < w := List.mem_range.mp hj
      have hU := τOf_eq net hn hw' (.U j x) (mem_U n w j x hjw hx)
      simp only [keyOf] at hU
      rw [hU]
      show (decide (net.output.w j = 1) && a j) = decide (w' j = 1)
      by_cases ha : a j <;> simp [ha, hw'def]
    have hV : ∀ j ∈ List.range w, τOf net (vid 8 [j, x]) = decide (w' j = -1) := by
      intro j hj
      have hjw : j < w := List.mem_range.mp hj
      have hV := τOf_eq net hn hw' (.V j x) (mem_V n w j x hjw hx)
      simp only [keyOf] at hV
      rw [hV]
      show (decide (net.output.w j = -1) && a j) = decide (w' j = -1)
      by_cases ha : a j <;> simp [ha, hw'def]
    have hcnt : ∀ i ≤ 2 * (List.range w).length,
        cnt (τOf net) lits i = genCount w' (List.range w) i :=
      cnt_litsOfKeys (τOf net) w' _ _ (List.range w) hU hV
    have hwire : ∀ i, 1 ≤ i → i ≤ lits.length → ∀ c, 1 ≤ c → c ≤ i →
        τOf net (vid 10 [x, i, c]) = decide (c ≤ cnt (τOf net) lits i) := by
      intro i hi1 hile c hc1 hci
      have hiB : i < 2 * w + 1 := by omega
      have hcB : c < 2 * w + 1 := by omega
      have hD := τOf_eq net hn hw' (.D x i c) (mem_D n w x i c hx hiB hcB)
      simp only [keyOf] at hD
      rw [hD]
      show decide (c ≤ genCount w' (List.range w) i) = _
      rw [hcnt i (by rw [List.length_range]; omega)]
    have hTheta : ∀ tt < 2 * w + 2,
        τOf net (vid 5 [tt]) = decide ((tt : Int) - w ≤ thetaVal) := by
      intro tt htt
      have hTo := τOf_eq net hn hw' (.To tt) (mem_To n w tt htt)
      simp only [keyOf] at hTo
      rw [hTo]; rfl
    have hw'bound : ∀ j ∈ List.range w, w' j = -1 ∨ w' j = 0 ∨ w' j = 1 := by
      intro j hj
      have hjw : j < w := List.mem_range.mp hj
      by_cases ha : a j
      · rcases net.output.hw j hjw with h | h | h <;> simp [hw'def, ha, h]
      · simp [hw'def, ha]
    have hrealsum : ∑ j ∈ Finset.range w, net.output.w j * (if a j then (1 : Int) else 0)
        = ((List.range w).map w').sum := by
      rw [outSum_eq_range]
    have hgenc : (genCount w' (List.range w) (2 * (List.range w).length) : Int) =
        ((List.range w).map w').sum + (List.range w).length :=
      hiddenCount_eq_sum w' (List.range w) hw'bound
    have hcntfull : cnt (τOf net) lits lits.length = genCount w' (List.range w) lits.length :=
      hcnt lits.length (by omega)
    have hAct : τOf net (vid 11 [x]) =
        decide (thetaVal ≤ (cnt (τOf net) lits lits.length : Int) -
          (lits.length / 2 : Nat)) := by
      have hB := τOf_eq net hn hw' (.Bx x) (mem_Bx n w x hx)
      simp only [keyOf] at hB
      rw [hB]
      show net.output.eval a = _
      rw [Neuron.eval_clamp, hrealsum, hcntfull, hlen, hgenc,
        show (2 * (List.range w).length) / 2 = (List.range w).length from by omega]
      have : (((List.range w).map w').sum + ((List.range w).length : Int)) -
          ((List.range w).length : Int) = ((List.range w).map w').sum := by ring
      rw [this]
      simp only [hthetaVal, clampTheta]
    have hNtot : lits.length ≤ 2 * w := by omega
    exact activation_sat lits w (fun t => vid 5 [t]) (vid 11 [x])
      (fun i c => vid 10 [x, i, c]) (τOf net) h0 thetaVal hwire hTheta hAct hNtot cl hcore
  · -- the final unit clause asserting `b = fx`
    simp only [List.mem_singleton] at hb
    subst hb
    have hBeq := τOf_eq net hn hw' (.Bx x) (mem_Bx n w x hx)
    simp only [keyOf] at hBeq
    have hbval : valOf net (Idx.Bx x) = fx := by
      show net.eval (fromBits x) = fx
      exact hfx
    unfold Rup.Sat
    by_cases hfxv : fx
    · refine ⟨pos (vid 11 [x]), by simp [hfxv], ?_⟩
      rw [litTrue_pos, hBeq, hbval]; exact hfxv
    · refine ⟨nlit (vid 11 [x]), by simp [hfxv], ?_⟩
      rw [litTrue_nlit, hBeq, hbval]
      revert hfxv; cases fx <;> simp

/-- Main soundness theorem: if `net` computes `f` exactly, `τOf net` satisfies every clause of
`encode n w f`. -/
theorem encode_sat {n w : Nat} (net : Network n w) (hn : n ≤ 8) (hw' : w ≤ 8) (f : Nat → Bool)
    (hC : net.Computes f) :
    ∀ cl ∈ encode n w f, Rup.Sat (τOf net) cl := by
  have h0 : τOf net 0 = true := τOf_zero net
  unfold encode
  intro cl hcl
  simp only [List.mem_append] at hcl
  rcases hcl with ((hA | hB) | hC') | hD
  · -- hidden shape clauses
    simp only [List.mem_flatMap] at hA
    obtain ⟨j, hj, hcl⟩ := hA
    have hjw : j < w := List.mem_range.mp hj
    have hPQ : ∀ i < n, ¬ (τOf net (vid 0 [j, i]) = true ∧ τOf net (vid 1 [j, i]) = true) := by
      intro i hi
      have hP := τOf_eq net hn hw' (.P j i) (mem_P n w j i hjw hi)
      simp only [keyOf] at hP
      have hQ := τOf_eq net hn hw' (.Q j i) (mem_Q n w j i hjw hi)
      simp only [keyOf] at hQ
      rw [hP, hQ]
      intro ⟨h1, h2⟩
      have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      rw [e1] at e2; simp at e2
    have hT : ∀ t < 2 * n + 2, τOf net (vid 2 [j, t]) = decide ((t : Int) - n ≤
        clampTheta n (net.hidden j).theta) := by
      intro t ht
      have := τOf_eq net hn hw' (.T j t) (mem_T n w j t hjw ht)
      simp only [keyOf] at this
      rw [this]; rfl
    have hlo : -(n : Int) ≤ clampTheta n (net.hidden j).theta := le_max_left _ _
    exact hiddenShape_sat (τOf net) n j (clampTheta n (net.hidden j).theta) hPQ hT hlo cl hcl
  · -- output shape clauses
    have hPQ : ∀ j < w, ¬ (τOf net (vid 3 [j]) = true ∧ τOf net (vid 4 [j]) = true) := by
      intro j hj
      have hPo := τOf_eq net hn hw' (.Po j) (mem_Po n w j hj)
      simp only [keyOf] at hPo
      have hQo := τOf_eq net hn hw' (.Qo j) (mem_Qo n w j hj)
      simp only [keyOf] at hQo
      rw [hPo, hQo]
      intro ⟨h1, h2⟩
      have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      rw [e1] at e2; simp at e2
    have hT : ∀ t < 2 * w + 2, τOf net (vid 5 [t]) = decide ((t : Int) - w ≤
        clampTheta w net.output.theta) := by
      intro t ht
      have := τOf_eq net hn hw' (.To t) (mem_To n w t ht)
      simp only [keyOf] at this
      rw [this]; rfl
    have hlo : -(w : Int) ≤ clampTheta w net.output.theta := le_max_left _ _
    exact outputShape_sat (τOf net) w (clampTheta w net.output.theta) hPQ hT hlo cl hB
  · -- per-input clauses: hidden activations, then output activation
    simp only [List.mem_flatMap, List.mem_append] at hC'
    obtain ⟨x, hx, hcl⟩ := hC'
    have hx' : x < 2 ^ n := List.mem_range.mp hx
    rcases hcl with ⟨j, hj, hcl⟩ | hout
    · have hjw : j < w := List.mem_range.mp hj
      exact hiddenActivation_sat net hn hw' j x hjw hx' cl hcl
    · exact outputActivation_sat net hn hw' x hx' (f x) (hC x hx') cl hout
  · -- the trailing `[[trueLit]]`
    simp only [List.mem_singleton] at hD
    subst hD
    exact ⟨trueLit, by simp, by rw [show trueLit = pos 0 from rfl, litTrue_pos]; exact h0⟩

end Net
