import FiniteHilbert.FormEigenspace
import FiniteHilbert.InvariantPlaneCost
import FiniteHilbert.ConjugateIdeal
import FiniteHilbert.FlowTwist
import FiniteHilbert.FlowCoordinates

/-!
# Transporting terminal planes of equations

A matrix defined over the base commutes with coefficient transport.
A relation plane invariant under transport determines a fixed ideal,
even if its individual basis vectors are moved.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable (hd : 2 ≤ lastDegree H) (T : Square (embDim H))

def formTransport (n d : ℕ) : Coordinates.Transport (Forms n d) ↥(Exponents n d) where
  read := formCoeffs n d
  injective := coeffs_injective n d
  act := conjugate
  coord σ f i := MvPolynomial.coeff_map σ.toRingHom f.val i.val

theorem induced_commutes (σ : ℂ ≃+* ℂ) (ht : ∀ i j, σ (T i j) = T i j) :
    (formTransport _ _).commutes (induced hd T) σ :=
  fun _ ↦ Subtype.ext (field_commutes σ ht _)

variable {a : Space H}

theorem induced_preserves (h : Shape H r) (ht : T ∈ stabilizer a) :
    ∀ f ∈ relations a, induced h.degree T f ∈ relations a := by
  intro f hf
  exact (relation_mem _ _).mpr (ht ⟨f,hf⟩)

theorem stable_relations (h : Shape H r) {σ : ℂ ≃+* ℂ}
    (hs : (formTransport _ _).preserves σ (relations a)) :
    twistPoint σ a = a := by
  have hi : relations (twistPoint σ a) ≤ relations a := by
    intro f hf
    let g := conjugate σ.symm f
    have he : conjugate σ g = f :=
      Subtype.ext ((polyAut σ _).apply_symm_apply f.val)
    rw [← he]
    apply hs
    rw [relation_mem]
    apply (mem_transport σ _ _).mp
    rw [relation_mem] at hf
    have ht : truncAut σ H (proj H g.val) = proj H f.val :=
      (truncAut_mk σ _).trans (congrArg (proj H) (congrArg Subtype.val he))
    rw [ht]
    exact hf
  have he := Submodule.eq_of_le_of_finrank_le hi (by rw [relations_dim h,relations_dim h])
  apply h.plane_injective
  exact (Submodule.map_injective_of_injective
    (f := (homogeneousEquiv H).symm.toLinearMap) (homogeneousEquiv H).symm.injective) he

end FiniteHilbert.Terminal.Flow
