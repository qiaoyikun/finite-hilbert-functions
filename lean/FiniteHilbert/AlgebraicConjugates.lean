import FiniteHilbert.ConjugateDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Minimal polynomials and conjugacy in the complex numbers

For an algebraic element, equality of minimal polynomials suffices:
the isomorphism of simple extensions extends to an automorphism of ℂ.
-/

noncomputable section
open Polynomial
namespace FiniteHilbert.Parameters

variable {L : Subfield ℂ} {x y : ℂ}

theorem minpoly_eq_iff_conjugate (hx : IsAlgebraic L x) :
    minpoly L x = minpoly L y ↔ ∃ σ, Fixes L ∅ σ ∧ σ x = y := by
  constructor
  · intro he
    let E := IntermediateField.adjoin L {x}
    let F := IntermediateField.adjoin L {y}
    letI : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    letI : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
    let φ : E →ₐ[L] ℂ := F.val.comp (minpoly.algEquiv hx he).toAlgHom
    obtain ⟨σ,hσ,hφ⟩ := extend_embedding φ
    refine ⟨σ,hσ,(hφ (IntermediateField.AdjoinSimple.gen L x)).trans ?_⟩
    exact congrArg F.val (minpoly.algEquiv_apply hx he)
  rintro ⟨σ,hσ,rfl⟩
  let f : ℂ →ₐ[L] ℂ := ⟨σ.toRingHom,fun r ↦ hσ.1 _ r.property⟩
  exact (minpoly.algHom_eq f f.injective x).symm

/-- Distinct monic irreducible factors, with units and multiplicity removed. -/
def factors (P : Polynomial L) : Set (Polynomial L) :=
  {Q | Q.Monic ∧ Irreducible Q ∧ Q ∣ P}

theorem factors_eq (P : Polynomial L) (hp : P ≠ 0) :
    factors P = minpoly L '' {z : ℂ | aeval z P = 0} := by
  ext Q
  constructor
  · rintro ⟨hm,hi,hd⟩
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ Q (degree_pos_of_irreducible hi).ne'
    exact ⟨x,aeval_eq_zero_of_dvd_aeval_eq_zero hd hx,
      (minpoly.eq_of_irreducible_of_monic hi hx hm).symm⟩
  rintro ⟨x,hx,rfl⟩
  have hi : IsIntegral L x := IsAlgebraic.isIntegral ⟨P,hp,hx⟩
  exact ⟨minpoly.monic hi,minpoly.irreducible hi,minpoly.dvd _ _ hx⟩


theorem irreducible_iff_one_factor {P : Polynomial L} (hp : P.Monic) (hs : P.Separable) :
    Irreducible P ↔ (factors P).ncard = 1 := by
  rw [Set.ncard_eq_one]
  constructor
  · intro hi
    refine ⟨P,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hp,hi,dvd_refl _⟩)⟩
    rintro Q ⟨hm,hq,hd⟩
    exact eq_of_monic_of_associated hm hp ((hq.dvd_irreducible_iff_associated hi).mp hd)
  rintro ⟨Q,he⟩
  have hQ : Q ∈ factors P := he.symm ▸ Set.mem_singleton Q
  obtain ⟨_,hq,R,rfl⟩ := hQ
  by_cases hu : IsUnit R
  · exact (associated_mul_unit_right _ _ hu).irreducible hq
  obtain ⟨T,hm,ht,hd⟩ := exists_monic_irreducible_factor R hu
  have ht' : T ∈ factors (Q * R) := ⟨hm,ht,hd.trans (dvd_mul_left R Q)⟩
  rw [he,Set.mem_singleton_iff] at ht'
  subst T
  exact (hq.not_isUnit (hs.squarefree Q (mul_dvd_mul_left _ hd))).elim

end FiniteHilbert.Parameters
