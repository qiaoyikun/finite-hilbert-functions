import FiniteHilbert.LeadingLayer
import FiniteHilbert.AllImages

/-!
# Start with a specified eigenvalue, then work on its shifted image
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {u : ℕ} {k : Subfield ℂ} {B : Set ℂ} {A D : Module.End ℂ V}
variable [Fintype ι]

variable {t : ℂ}

theorem first_profile (hw : ∀ x ∈ W, D x ∈ W) (ht : D.HasEigenvalue t)
    (hd : ∀ s : ℂ, finrank ℂ (LinearMap.range (D-t • 1) ⊓
      D.eigenspace s : Submodule ℂ V) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ) :
    C.Profiled (Leading (finrank ℂ (D.eigenspace t)) u) (fieldOf k B) ⊤ W := by
  let F := D-t • 1
  have hf : ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes F σ := by
    intro σ hσ
    have hσ' : Fixes k B σ :=
      ⟨fun z hz ↦ hσ.1 z (base_le k B hz),fun z hz ↦ hσ.1 z (subset_fieldOf k B hz)⟩
    exact C.shift_commutes (h σ hσ') (hσ.1 t (C.eigen_field h ht))
  have hfW : W.map F ≤ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact W.sub_mem (hw _ hx) (W.smul_mem t hx)
  refine C.profile_lift (P := Layers u) le_top hfW ?_ hf (fun _ _ _ _ ↦ trivial) ?_
  · intro _ _ _ _ _ hl he
    rw [top_inf_eq] at he
    rw [Module.End.eigenspace_def]
    exact .step hl he
  rw [Submodule.map_top]
  refine C.layers_on_image ?_ hd h ?_ ?_ hf
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨D v,hw v hv,by
      simp [F,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]⟩
  · rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  intro v
  simp [F,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]

theorem first_layers {r q : ℕ} (hw : ∀ x ∈ W, D x ∈ W) (ht : D.HasEigenvalue t)
    (hd : ∀ s : ℂ, finrank ℂ (LinearMap.range (D-t • 1) ⊓
      D.eigenspace s : Submodule ℂ V) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    (hv : finrank ℂ V = r+q) (he : finrank ℂ W = r) :
    ∃ (c : ℕ) (Z : Set ℂ), Z.Finite ∧ Z.ncard ≤ c ∧
      Leading (finrank ℂ (D.eigenspace t)) u r q c ∧
      ∀ σ, Fixes (fieldOf k B) Z σ → C.preserves σ W := by
  have hl := C.first_profile hw ht hd h
  unfold Profiled at hl
  rwa [finrank_top,hv,he,Nat.add_sub_cancel_left] at hl

end FiniteHilbert.Coordinates.Transport
