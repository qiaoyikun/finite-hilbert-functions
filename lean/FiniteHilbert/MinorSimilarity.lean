import FiniteHilbert.UpperMinorIndex
import FiniteHilbert.PencilSimilarity
import FiniteHilbert.SimilarityRanks

/-! Equality of minor spaces gives similarity, and then congruence with fixed outputs. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

theorem similar_of_upper (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hs : ∀ k ≤ n, n ≤ 2*k → system A k = system B k) : Similar (op h) (op g) := by
  apply SameRanks.similar
  refine ⟨rfl,fun t j hj _ ↦ ?_⟩
  have h₁ := upper_nullity h g (fun k hk hn ↦ (hs k hk hn).le) t hj
  have h₂ := upper_nullity g h (fun k hk hn ↦ (hs k hk hn).ge) t hj
  have a := (shift (op h) t ^ j).finrank_range_add_finrank_ker
  have b := (shift (op g) t ^ j).finrank_range_add_finrank_ker
  unfold ranks
  omega

theorem congruent_of_similar (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hs : Similar (op h) (op g)) :
    ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) := by
  obtain ⟨u,hu⟩ := hs
  let v := (h.pairing.trans u.dualMap.symm).trans g.pairing.symm
  have he (x y) : first (tensor A x y) = first (tensor B (u x) (v y)) := by
    rw [tensor_symm A,tensor_symm B,← h.pair,← g.pair]
    unfold v
    rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply,
      ← LinearEquiv.dualMap_apply,u.dualMap.apply_symm_apply]
  have hv (x y) : tensor A x y = tensor B (u x) (v y) := by
    apply split_rows (he x y)
    rw [← ratio_spec h second,← ratio_spec g second,he,hu]
  obtain ⟨f,hf⟩ := symmetrize (tensor B) (tensor_symm B) u v
    (fun x y ↦ by rw [← hv,← hv,tensor_symm])
  exact ⟨f,fun x y ↦ (hv x y).trans (hf x y)⟩

end FiniteHilbert.SymSq.Minors
