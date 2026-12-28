import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! One scalar normalizes every weight for a family of field automorphisms. -/
namespace FiniteHilbert.Weights

variable {K : Type*} [Field K] {n m : ℕ} {x y : K}

/-- The relation may allow more than one multiplier for the same automorphism. -/
def HasWeight (R : (K ≃+* K) → K → Prop) (n : ℕ) (x : K) : Prop :=
  ∀ σ w, R σ w → σ x = w^n * x

variable {R : (K ≃+* K) → K → Prop}

theorem HasWeight.lower (hx : HasWeight R n x) (hy : HasWeight R m y) (he : y ≠ 0)
    (h : m ≤ n) : HasWeight R (n-m) (x / y) := by
  intro σ w hs
  rw [map_div₀]
  apply (div_eq_iff (σ.map_ne_zero_iff.mpr he)).mpr
  rw [hx σ w hs,hy σ w hs,← Nat.sub_add_cancel h,pow_add]
  rw [Nat.add_sub_cancel]
  rw [mul_mul_mul_comm,div_mul_cancel₀ _ he]

variable [IsAlgClosed K]

/-- No multiplicative law or single-valuedness of the relation is required. -/
theorem normalize (R : (K ≃+* K) → K → Prop) :
    ∃ a : K, a ≠ 0 ∧ ∀ (n : ℕ) (x : K), HasWeight R n x →
      ∀ σ w, R σ w → σ (x / a^n) = x / a^n := by
  classical
  by_cases hs : ∃ m, 0 < m ∧ ∃ y, y ≠ 0 ∧ HasWeight R m y
  · obtain ⟨hm,y,hy,h⟩ := Nat.find_spec hs
    obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq y hm
    have ha : a ≠ 0 := fun e ↦ hy (by rw [e,zero_pow hm.ne'])
    refine ⟨a,ha,?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx σ w hw
      rcases Nat.eq_zero_or_pos n with rfl|hp
      · simpa using hx σ w hw
      by_cases he : x = 0
      · simp [he]
      have hl := Nat.find_min' hs ⟨hp,x,he,hx⟩
      have hi := ih _ (Nat.sub_lt hp hm) _ (hx.lower h hy hl) σ w hw
      rwa [div_div,← pow_add,Nat.add_sub_of_le hl] at hi
  refine ⟨1,one_ne_zero,fun n x hx σ w hw ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · simpa using hx σ w hw
  have he : x = 0 := by_contra fun h ↦ hs ⟨_,hp,x,h,hx⟩
  simp [he]

end FiniteHilbert.Weights
