import FiniteHilbert.TerminalChanges
import FiniteHilbert.TerminalPerp

/-!
# The transpose substitution

For every full change of generators there is a substitution on the
other truncation adjoint to it in the apolar pairing. Here the adjoint
acts backwards, so the comparison of the orbit maps uses its inverse.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

def transposed (g : Change H) : Change K :=
  let e := identifyVec h.letters
  (e.symm.trans (SymSq.transpose g)).trans e

theorem transposed_pair (g : Change H) (x : Vec (embDim H)) (y : Vec (embDim K)) :
    SymSq.dual _ (g x) (identifyVec h.letters.symm y) =
    SymSq.dual _ x (identifyVec h.letters.symm (h.transposed g y)) := by
  rw [← letters_symm h.letters,SymSq.dual_symm,← SymSq.dual_transpose,SymSq.dual_symm]
  simp only [transposed,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem has_adjoint (f : Move H) :
    ∃ b : Move K, ∀ z w, h.polar (action f z) w = h.polar z (action b w) := by
  obtain ⟨g,hg⟩ := linear_part (by have := h.left.degree; omega) f
  obtain ⟨b,hb⟩ := realize (h.transposed g)
  refine ⟨b,?_⟩
  let L := h.polar.toLinearMap.comp (action f).toLinearMap
  let R := (action b).dualMap.toLinearMap.comp h.polar.toLinearMap
  have he : L = R := by
    apply power_ext
    intro x
    apply power_ext
    intro y
    change h.polar (action f (purePower H x)) (purePower K y) =
      h.polar (purePower H x) (action b (purePower K y))
    rw [hg,hb,polar_powers,polar_powers,h.transposed_pair]
  exact fun z w ↦ DFunLike.congr_fun (DFunLike.congr_fun he z) w

theorem move_perp {S T : Submodule ℂ (W H)} (f : Move H)
    (hf : ∀ z, z ∈ S ↔ action f z ∈ T) :
    ∃ b : Move K, ∀ w, w ∈ h.perp T ↔ action b w ∈ h.perp S := by
  obtain ⟨b,hb⟩ := h.has_adjoint f
  refine ⟨b,fun w ↦ ?_⟩
  rw [mem_perp,mem_perp]
  constructor
  · intro h₁ z hz
    rw [← hb]
    exact h₁ _ ((hf _).mp hz)
  intro h₁ z hz
  obtain ⟨x,rfl⟩ := (action f).surjective z
  rw [hb]
  exact h₁ _ ((hf _).mpr hz)

end FiniteHilbert.Terminal.Paired
