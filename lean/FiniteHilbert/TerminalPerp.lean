import FiniteHilbert.TerminalPairing

/-!
# Orthogonal complements as presentation spaces
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

def perp (S : Submodule ℂ (W H)) : Submodule ℂ (W K) :=
  S.dualAnnihilator.comap h.flip.polar.toLinearMap

theorem mem_perp (S : Submodule ℂ (W H)) (w : W K) :
    w ∈ h.perp S ↔ ∀ z ∈ S, h.polar z w = 0 := by
  change h.flip.polar w ∈ S.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  simp_rw [h.polar_symm]

theorem dim_perp (S : Submodule ℂ (W H)) :
    finrank ℂ S + finrank ℂ (h.perp S) = lastSize H + lastSize K := by
  have := finiteDimensional_trunc H
  rw [perp,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,h.left.size]

@[simp] theorem perp_perp (S : Submodule ℂ (W H)) : h.flip.perp (h.perp S) = S := by
  have := finiteDimensional_trunc H
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact (h.flip.mem_perp _ z).mpr fun w hw ↦ (h.polar_symm z w).symm.trans
      ((h.mem_perp _ _).mp hw _ hz)
  have he := h.dim_perp S
  have hf := h.flip.dim_perp (h.perp S)
  omega

def opposite (a : Space H) : Space K :=
  h.right.present (h.perp (plane a)) (by
    have he := h.dim_perp (plane a)
    rw [h.left.plane_dim] at he
    omega)

@[simp] theorem plane_opposite (a : Space H) : plane (h.opposite a) = h.perp (plane a) :=
  h.right.plane_present _ _

@[simp] theorem opposite_opposite (a : Space H) : h.flip.opposite (h.opposite a) = a := by
  apply h.left.plane_injective
  rw [plane_opposite,plane_opposite,perp_perp]

def presentations : Space H ≃ Space K where
  toFun := h.opposite
  invFun := h.flip.opposite
  left_inv := h.opposite_opposite
  right_inv := h.flip.opposite_opposite

end FiniteHilbert.Terminal.Paired
