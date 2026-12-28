import FiniteHilbert.SharedCoefficients
import FiniteHilbert.AlgebraicConjugates
import FiniteHilbert.PointOrbits

/-!
# Conjugacy of tuples is equality of their polynomial relations

Match coordinates successively. The algebraic case uses the minimal
polynomial, the transcendental case uses homogeneity over a subfield.
-/

noncomputable section
open MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι : Type} {k : Subfield ℂ} {x y : ι → ℂ}

def SameRelations (k : Subfield ℂ) (x y : ι → ℂ) : Prop :=
  ∀ p : MvPolynomial ι k, aeval x p = 0 ↔ aeval y p = 0

theorem same_single {K : Subfield ℂ} {u v : ℂ}
    (h : ∀ p : Polynomial K, Polynomial.aeval u p = 0 ↔ Polynomial.aeval v p = 0) :
    ∃ σ, Fixes K ∅ σ ∧ σ u = v := by
  by_cases hu : IsAlgebraic K u
  · apply (minpoly_eq_iff_conjugate hu).mp
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hu.isIntegral)
      ((h _).mp (minpoly.aeval _ _)) (minpoly.monic hu.isIntegral)
  have hv : ¬ IsAlgebraic K v := by
    rintro ⟨p,hp,he⟩
    exact hu ⟨p,hp,(h p).mpr he⟩
  exact conjugate_transcendentals (mt (mem_algebraic_iff K).mp hu)
    (mt (mem_algebraic_iff K).mp hv)

theorem SameRelations.next (he : SameRelations k x y) {s : Finset ι}
    (h : ∀ j ∈ s, x j = y j) (i : ι) :
    ∃ σ, Fixes k ∅ σ ∧ (∀ j ∈ s, σ (x j) = x j) ∧ σ (x i) = y i := by
  have hp (p : Polynomial (matchingField k x s)) :
      Polynomial.aeval (x i) p = 0 ↔ Polynomial.aeval (y i) p = 0 := by
    obtain ⟨f,g,hx,hy,h₁,h₂⟩ := coupled_eval h i p
    simpa only [h₁,h₂,mul_eq_zero,hx,hy,or_false] using he f
  obtain ⟨σ,hσ,hz⟩ := same_single hp
  exact ⟨σ,⟨fun z hz ↦ hσ.1 z (matching_base k x s hz),hσ.2⟩,
    fun j hj ↦ hσ.1 (x j) (matching_mem k x hj),hz⟩

theorem SameRelations.match_on (h : SameRelations k x y) (s : Finset ι) :
    ∃ σ, Fixes k ∅ σ ∧ ∀ i ∈ s, σ (x i) = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Fixes.refl _ _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hσ,hs⟩ := ih
    have he : SameRelations k (σ ∘ x) y := fun p ↦ by
      rw [eval_over_twist hσ,map_eq_zero_iff σ σ.injective,h p]
    obtain ⟨τ,hτ,ht,hi⟩ := he.next (s := s) hs i
    refine ⟨_,hσ.trans hτ,fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    exact (ht j hj).trans (hs j hj)

theorem conjugate_iff_sameRelations [Fintype ι] :
    y ∈ conjugates k x ↔ SameRelations k x y := by
  constructor
  · rintro ⟨σ,hσ,rfl⟩ p
    rw [eval_over_twist hσ,map_eq_zero_iff σ σ.injective]
  intro h
  obtain ⟨σ,hσ,he⟩ := h.match_on Finset.univ
  exact ⟨σ,hσ,funext fun i ↦ he i (Finset.mem_univ i)⟩

end FiniteHilbert.Parameters
