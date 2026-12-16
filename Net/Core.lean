module
public import Challenge


@[expose] public section

@[expose] public section

namespace Net

/-- The real weighted sum lies in `[-k, k]` (each term is in `{-1,0,1}`). -/
theorem Neuron.sum_bound {k} (nr : Neuron k) (z : Nat → Bool) :
    -(k : Int) ≤ ∑ i ∈ Finset.range k, nr.w i * (if z i then (1 : Int) else 0) ∧
    ∑ i ∈ Finset.range k, nr.w i * (if z i then (1 : Int) else 0) ≤ k := by
  have hterm : ∀ i ∈ Finset.range k,
      -(1 : Int) ≤ nr.w i * (if z i then (1 : Int) else 0) ∧
      nr.w i * (if z i then (1 : Int) else 0) ≤ 1 := by
    intro i hi
    rcases nr.hw i (Finset.mem_range.mp hi) with h | h | h <;>
      rcases z i with _ | _ <;> simp [h]
  constructor
  · calc -(k : Int) = ∑ _i ∈ Finset.range k, (-1 : Int) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => (hterm i hi).1)
  · calc _ ≤ ∑ _i ∈ Finset.range k, (1 : Int) := Finset.sum_le_sum (fun i hi => (hterm i hi).2)
      _ = k := by simp

/-- Clamping `theta` to `[-k, k+1]` never changes the neuron's output: the real sum is always
in `[-k, k]`, so a threshold outside that range gives a constant (resp. `[-k,k+1]`-boundary)
comparison, which clamping preserves. -/
theorem Neuron.eval_clamp {k} (nr : Neuron k) (z : Nat → Bool) :
    nr.eval z = decide (max (-(k : Int)) (min (k + 1) nr.theta)
      ≤ ∑ i ∈ Finset.range k, nr.w i * (if z i then (1 : Int) else 0)) := by
  obtain ⟨hlo, hhi⟩ := nr.sum_bound z
  unfold Neuron.eval
  congr 1
  rw [eq_iff_iff]
  constructor <;> intro h <;> omega

end Net
