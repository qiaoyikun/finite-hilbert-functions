import FiniteHilbert.DiscreteSlopes

/-! Every index minimizes the sequence for an integral weight. -/
namespace FiniteHilbert.PencilIndex

variable {n k : ℕ} {f : ℕ → ℕ}

def weightedValue (n : ℕ) (f : ℕ → ℕ) (j i : ℕ) := j * (n-i) + f i

theorem weight_step (j : ℕ) (hk : k < n) :
    j * (n-k) = j * (n-(k+1)) + j := by
  rw [← Nat.mul_succ,show (n-(k+1)).succ = n-k by omega]

theorem ConvexOnRange.weighted (h : ConvexOnRange n f) (j : ℕ) :
    ConvexOnRange n (weightedValue n f j) := by
  intro i hi
  unfold weightedValue
  have he := h i hi
  have hu := weight_step j (show i < n by omega)
  have hv := weight_step j (show i+1 < n by omega)
  omega

theorem ConvexOnRange.supporting (h : ConvexOnRange n f) (hb : ∀ i ≤ n, f i ≤ i)
    (hk : k ≤ n) : ∃ j ≤ n, ∀ i ≤ n, weightedValue n f j k ≤ weightedValue n f j i := by
  have hf : f 0 = 0 := Nat.eq_zero_of_le_zero (hb 0 (Nat.zero_le _))
  cases k with
  | zero =>
    refine ⟨0,Nat.zero_le _,fun i _ ↦ ?_⟩
    simp [weightedValue,hf]
  | succ k =>
    let j := f (k+1) - f k
    have hj : j ≤ n := Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (hb _ hk) hk)
    have he := h.nondec hf (show k < n by omega)
    refine ⟨j,hj,(h.weighted j).minimum hk ?_ ?_⟩
    · rintro i hi
      have hki : i = k := by omega
      subst i
      unfold weightedValue
      have := weight_step j (show k < n by omega)
      omega
    intro hi
    have hc := h k hi
    unfold weightedValue
    have := weight_step j hi
    omega

end FiniteHilbert.PencilIndex
