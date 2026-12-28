import FiniteHilbert.LetterSupport

/-!
# Doubled eigenvalues and a spanning family when all letters separate
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem support_vectors (T : Square n) :
    ∃ v : ↥(support T) → Vec n, LinearIndependent ℂ v ∧
      ∀ i, letters T (v i) = (i.val/2) • v i := by
  choose v hv using fun i : support T ↦
    ((pos_iff T i.val).mp i.property).exists_hasEigenvector
  refine ⟨v,?_,fun i ↦ (hv i).apply_eq_smul⟩
  apply (2 • letters T).eigenvectors_linearIndependent (support T) v
  intro i
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,(hv i).2⟩
  rw [LinearMap.smul_apply,(hv i).apply_eq_smul]
  simp only [two_smul,← add_smul,add_halves]

theorem support_size (T : Square n) : (support T).ncard ≤ n := by
  obtain ⟨v,hv,_⟩ := support_vectors T
  letI : Fintype ↥(support T) := (finite_weights T).fintype
  have hi := hv.fintype_card_le_finrank
  rwa [← Nat.card_eq_fintype_card,Set.Nat.card_coe_set_eq,Module.finrank_pi,
    Fintype.card_fin] at hi

theorem support_span (h : n ≤ (support T).ncard) :
    ∃ v : ↥(support T) → Vec n, Submodule.span ℂ (Set.range v) = ⊤ ∧
      ∀ i, letters T (v i) = (i.val/2) • v i := by
  obtain ⟨v,hv,he⟩ := support_vectors T
  letI : Fintype ↥(support T) := (finite_weights T).fintype
  refine ⟨v,?_,he⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hv,← Nat.card_eq_fintype_card,Set.Nat.card_coe_set_eq,
    Module.finrank_pi,Fintype.card_fin]
  exact le_antisymm (support_size T) h

end FiniteHilbert.Terminal.Quadrics
