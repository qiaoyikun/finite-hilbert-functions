import FiniteHilbert.SimpleRelations

/-! Binary normal forms in the notation of the paper. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.TwoStrings

variable {A : LocalModel} {a s : ℕ}

theorem rank_two (ha : HasHilbert A (hilbert a s)) {i : ℕ} (hi : i < a) :
    layerRank A (i+1) = 2 := by
  have h := layerRank_add A (i+1)
  rw [ha.power_rank, ha.power_rank, tail_sum, tail_sum] at h
  omega

theorem form (ha : HasHilbert A (hilbert a s)) (ha' : 2 ≤ a) :
    ∃ (x y : A.carrier) (k : ℕ), Gen A x y ∧ 2 ≤ k ∧ k ≤ a+s+1 ∧ y^2 = x^k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' ha'
  obtain ⟨x,y,k,g,hk,he⟩ := HilbertModality.Binary.form (t := t) (s := s) ha
  exact ⟨x,y,k,g,Binary.exponent_ge_two g (rank_two ha (by omega : 0 < t+2)) he,hk,he⟩

/-- The cutoff, in ordinary powers of the maximal ideal. -/
theorem cutoff (ha : HasHilbert A (hilbert a s)) : maximal A^(a+s+1) = ⊥ := by
  rw [← degree a s]
  exact ha.2.2.1

end FiniteHilbert.TwoStrings
