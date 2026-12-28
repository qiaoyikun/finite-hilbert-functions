import FiniteHilbert.ProjectionDimension
import FiniteHilbert.DefinedOver
import HilbertModality.Components

/-!
# Equations on a full-dimensional projection

An equation over a subfield that vanishes on a full-dimensional
subset of affine space is the zero polynomial.
-/

noncomputable section
open MvPolynomial HilbertModality FiniteHilbert.Projection
namespace FiniteHilbert.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {S : Set (ι → ℂ)}

theorem full_equation (hd : affineDim S = natDim (Fintype.card ι))
    {p : MvPolynomial ι k} (hp : ∀ x ∈ S, aeval x p = 0) : p = 0 := by
  have hu : vanishingIdeal (Set.univ : Set (ι → ℂ)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro q hq
    exact Ideal.mem_bot.mpr (MvPolynomial.funext fun x ↦
      (mem_vanishingIdeal_iff.mp hq x trivial).trans (map_zero _).symm)
  obtain ⟨P,hP,hP'⟩ := common_minimalPrime_of_full_dimension (Set.subset_univ S) hd
    (by rw [Extra.univ_dim,natDim_le_natDim]; exact Nat.not_succ_le_self _)
  rw [hu] at hP'
  have he : vanishingIdeal S ≤ ⊥ := hP.1.2.trans
    (hP'.2 ⟨Ideal.bot_prime,le_rfl⟩ hP'.1.2)
  apply MvPolynomial.map_injective k.subtype k.subtype.injective
  rw [map_zero]
  apply Ideal.mem_bot.mp
  exact he (mem_vanishingIdeal_iff.mpr fun x hx ↦ (eval_over p x).trans (hp x hx))

variable {m : ℕ}

theorem values_equation (P : Fin m → ι → ℚ)
    (hd : affineDim (values P '' zeroLocus (vanishingIdeal S)) = natDim m)
    {p : MvPolynomial (Fin m) k} (hp : ∀ x ∈ S, aeval (values P x) p = 0) : p = 0 := by
  apply full_equation (S := values P '' zeroLocus (vanishingIdeal S)) (by simpa using hd)
  obtain ⟨q,hq⟩ := PolyOn.eval (values_poly P) (MvPolynomial.map k.subtype p)
  have he (x : ι → ℂ) : aeval (values P x) p = eval x q := (eval_over p _).symm.trans (hq x)
  have hv : q ∈ vanishingIdeal S :=
    mem_vanishingIdeal_iff.mpr fun x hx ↦ (he x).symm.trans (hp _ hx)
  rintro _ ⟨x,hx,rfl⟩
  exact (he x).trans (mem_zeroLocus_iff.mp hx q hv)

end FiniteHilbert.Parameters
