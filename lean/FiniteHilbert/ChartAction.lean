import FiniteHilbert.ChartAgreement
import FiniteHilbert.ChartConjugates

/-! A correcting map sends each auxiliary point to the one indexed
by the reindexed conjugate chart. One correction fixes the chosen
point for every automorphism of the field of definition. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}

def shiftChart (M : Change u σ) (hs : Fixes L ∅ σ) (t : ↥(charts L u v)) :
    ↥(charts L u v) := ⟨_,shift_mem M hs t.property⟩

def chartPerm (hf : (charts L u v).Finite) (M : Change u σ) (hs : Fixes L ∅ σ) :
    Equiv.Perm ↥(charts L u v) :=
  letI := hf.to_subtype
  let f := shiftChart (v := v) M hs
  have hi : Function.Injective f :=
    fun _ _ he ↦ Subtype.ext (shift_injective M (congrArg Subtype.val he))
  Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

variable {p : ↥(charts L u v) → ℂ}

theorem shift_point (hs : 3 ≤ distinct u)
    (hp : ∀ t, pointed (p t) u ∈ images (pointed n t.val))
    (M : Change u σ) (hσ : Fixes L ∅ σ) (t : ↥(charts L u v)) :
    M.bot (p t) ≠ 0 ∧ M.move (p t) = p (shiftChart M hσ t) := by
  apply M.agree hs
  have h₁ := (invariant_map σ _).trans (congrArg (σ ∘ ·) (invariant_eq.mpr (hp t)))
  have h₂ := invariant_eq.mp (h₁.trans (invariant_map σ _).symm)
  rw [pointed_map,pointed_map,map_natCast] at h₂
  apply images.trans (images.inverse h₂)
  have hv := pointed_permute (hp (shiftChart M hσ t)) M.perm
  have he : (shiftChart M hσ t).val ∘ M.perm = σ ∘ t.val :=
    funext fun i ↦ congrArg (σ ∘ t.val) (M.perm.symm_apply_apply i)
  rwa [he] at hv

theorem chart_fixes (hv : v ∈ images u)
    (hc : coefficientField E.toSubfield v = E.toSubfield)
    (hσ : Fixes E.toSubfield ∅ σ) (hl : Fixes L ∅ σ) :
    ∃ M : Change u σ, shiftChart M hl ⟨v,mem_charts hv L⟩ = ⟨v,mem_charts hv L⟩ := by
  obtain ⟨π,hπ⟩ := (fixes_coefficientField.mp
    (show Fixes (coefficientField E.toSubfield v) ∅ σ by rwa [hc])).2
  have he : σ ∘ v ∈ images (σ ∘ u) := by
    rw [← invariant_eq,invariant_map,invariant_map,invariant_eq.mpr hv]
  rw [hπ] at he
  obtain ⟨M,hM⟩ := change_exists (images.trans he (reindex (images.inverse hv) π))
  refine ⟨M,Subtype.ext ?_⟩
  change (σ ∘ v) ∘ M.perm.symm = v
  rw [hM,hπ]
  exact funext fun i ↦ congrArg v (π.apply_symm_apply i)

end FiniteHilbert.BinaryForms.Ordered
