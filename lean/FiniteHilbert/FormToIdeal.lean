import FiniteHilbert.SelectGenerators
import FiniteHilbert.FixedPresentation
import FiniteHilbert.CountableForms

/-!
# A finite free form gives a single invariant minimal presentation
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {k : Subfield ℂ} {a : Classes H}

theorem stable_of_form (ha : Descent.HasForm k a) :
    ∃ p : Space H, classOf p = a ∧ StableOver k p := by
  obtain ⟨t,B,hB⟩ := ha.record
  obtain ⟨F⟩ := RadicalFrame.nonempty (rep_models a)
  obtain ⟨π,hs,hm,hv⟩ := projection_from_basis a.out.property B F
  obtain ⟨p,hp,he⟩ := point_of_projection (a := a) hs hm
  refine ⟨p,he,fun τ hτ ↦ ?_⟩
  have hmul := twistOn_mul τ B (fun i j l ↦ algebraMap k ℂ (t.2 i j l)) hB
    (fun i j l ↦ hτ.1 _ (t.2 i j l).property)
  apply point_fixed_of_generators τ π hp _ hmul
  intro i
  obtain ⟨j,hj⟩ := hv i
  rw [hj]
  exact radPart_fixed τ F _ hmul (twistOn_basis τ B j)

end FiniteHilbert.Presentation
