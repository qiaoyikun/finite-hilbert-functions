import FiniteHilbert.LayeredPlane
import FiniteHilbert.OperatorBalance

/-!
# Successive images of an invariant plane

On the current ambient image choose an eigenvalue of the restricted
operator. Applying the corresponding linear factor strictly decreases
the ambient dimension and retains the invariant plane condition.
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

omit [Fintype ι] [FiniteDimensional ℂ V] in
theorem range_step (ha : ∀ v, A (D v) = D (A v)) (t : ℂ) :
    LinearMap.range ((D-t • 1).comp A) ≤ LinearMap.range A := by
  rintro _ ⟨v,rfl⟩
  exact ⟨D v - t • v,by simp [ha]⟩

theorem layers_on_image (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (LinearMap.range A ⊓ D.eigenspace t : Submodule ℂ V) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    (hx : W ≤ LinearMap.range A)
    (ha : ∀ v, A (D v) = D (A v))
    (hc : ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes A σ) :
    C.Layered u (fieldOf k B) (LinearMap.range A) W := by
  induction en : finrank ℂ (LinearMap.range A) using Nat.strong_induction_on generalizing A W with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst n
      have hr : LinearMap.range A = ⊥ := Submodule.finrank_eq_zero.mp hn
      have he := le_bot_iff.mp (hx.trans hr.le)
      rw [hr,he]
      refine ⟨0,∅,Set.finite_empty,by simp,by simpa using (Layers.nil (u := u)),?_⟩
      intro σ _
      intro x hx
      rw [Submodule.mem_bot] at hx
      rw [Submodule.mem_bot,hx]
      apply C.injective
      funext l
      rw [C.coord,map_zero,Pi.zero_apply,map_zero]
    obtain ⟨t,ht,hl,_⟩ := drop_rank ha (by omega)
    let F := D-t • 1
    have hf : ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes F σ := by
      intro σ hσ
      have hσ' : Fixes k B σ :=
        ⟨fun z hz ↦ hσ.1 z (base_le k B hz),fun z hz ↦ hσ.1 z (subset_fieldOf k B hz)⟩
      exact C.shift_commutes (h σ hσ') (hσ.1 t (C.eigen_field h ht))
    have hfW : W.map F ≤ W := by
      rintro _ ⟨x,hx,rfl⟩
      exact W.sub_mem (hw _ hx) (W.smul_mem t hx)
    have ht' := hd t
    rw [Module.End.eigenspace_def] at ht'
    apply C.layer_lift (A := F) hx hfW ht' hf (fun σ hs ↦ (hc σ hs).range C A)
    rw [← LinearMap.range_comp]
    apply ih _ (hl.trans_eq en) _ _ _ _ _ rfl
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨D v,hw v hv,by
        simp [F,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]⟩
    · exact fun s ↦ (Submodule.finrank_mono (inf_le_inf_right _ (range_step ha t))).trans (hd s)
    · rw [LinearMap.range_comp]
      exact Submodule.map_mono hx
    · exact commute_step ha t
    intro σ hs v
    rw [LinearMap.comp_apply,hf σ hs,hc σ hs,LinearMap.comp_apply]

theorem layers (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    (hx : W ≤ LinearMap.range A)
    (ha : ∀ v, A (D v) = D (A v))
    (hc : ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes A σ) :
    C.Layered u (fieldOf k B) (LinearMap.range A) W := by
  exact C.layers_on_image hw (fun t ↦ (Submodule.finrank_mono inf_le_right).trans (hd t))
    h hx ha hc

theorem full_layers {r q : ℕ} (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) ≤ u)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    (hv : finrank ℂ V = r+q) (he : finrank ℂ W = r) :
    ∃ (c : ℕ) (Z : Set ℂ), Z.Finite ∧ Z.ncard ≤ c ∧ Layers u r q c ∧
      ∀ σ, Fixes (fieldOf k B) Z σ → C.preserves σ W := by
  have hr : LinearMap.range (1 : Module.End ℂ V) = ⊤ :=
    LinearMap.range_eq_top.mpr fun v ↦ ⟨v,rfl⟩
  have hl := C.layers hw hd h (A := 1) (by rw [hr]; exact le_top)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  unfold Layered Profiled at hl
  rwa [hr,finrank_top,hv,he,Nat.add_sub_cancel_left] at hl

end FiniteHilbert.Coordinates.Transport
