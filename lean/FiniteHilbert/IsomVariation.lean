import FiniteHilbert.IsomDimension

/-!
# Linearized isomorphism equations

Translation by a fixed isomorphism gives an explicit linear equivalence
from derivations to the solutions of the linearized equations.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.OrbitParam
namespace FiniteHilbert.LawIsom

variable {d : ℕ} {b c : Law d} {x : Entries d}

def variations (b c : Law d) (x : Entries d) : Submodule ℂ (Endom d) where
  carrier := {D | ∀ u v, D (b u v) = c (D u) (lin x v) + c (lin x u) (D v)}
  zero_mem' := by intro u v; simp
  add_mem' := by
    intro D E hD hE u v
    simp only [LinearMap.add_apply, map_add, hD u v, hE u v]
    abel
  smul_mem' := by
    intro a D hD u v
    simp only [LinearMap.smul_apply, hD u v, map_smul, smul_add]

theorem variations_identity (b : Law d) :
    variations b b (coords (LinearMap.id)) = lawDerivations b := by
  ext D
  rw [mem_lawDerivations]
  change (∀ u v, D (b u v) = b (D u) (lin _ v) + b (lin _ u) (D v)) ↔ _
  rw [lin_coords]
  rfl

theorem compose_mem (h : x ∈ space b c) (D : Endom d) :
    (lin x).comp D ∈ variations b c x ↔ D ∈ lawDerivations b := by
  rw [mem_lawDerivations]
  have H : ∀ u v, lin x (b u v) = c (lin x u) (lin x v) := h.2
  constructor
  · intro hD u v
    apply (equiv h.1).injective
    change lin x _ = lin x _
    rw [map_add, H, H]
    exact hD u v
  intro hD u v
  simp only [LinearMap.comp_apply, hD, map_add, H]

def translate (h : x ∈ space b c) : lawDerivations b ≃ₗ[ℂ] variations b c x := by
  let e := (LinearEquiv.refl ℂ (Vec d)).arrowCongr (equiv h.1)
  refine e.ofSubmodules _ _ ?_
  ext D
  obtain ⟨E,rfl⟩ := e.surjective D
  change (∃ F ∈ lawDerivations b, e F = e E) ↔ (lin x).comp E ∈ variations b c x
  simp only [e.injective.eq_iff,exists_eq_right,compose_mem h]

theorem translate_apply (h : x ∈ space b c) (D : lawDerivations b) (u : Vec d) :
    (translate h D).val u = lin x (D.val u) := rfl

theorem variation_dimension (h : x ∈ space b c) :
    affineDim (space b c) = natDim (finrank ℂ (variations b c x)) := by
  rw [← (translate h).finrank_eq]
  exact dimension (nonempty_iff.mp ⟨x,h⟩)

end FiniteHilbert.LawIsom
