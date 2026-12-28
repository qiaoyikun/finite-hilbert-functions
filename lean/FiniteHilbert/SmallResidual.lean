import FiniteHilbert.SurvivingLetters
import FiniteHilbert.FormCeiling
import FiniteHilbert.MirrorWeight

/-!
# A quadratic weight after removing a large distinct letter kernel

The centered kernel survives, while the two opposite kernels
contribute at most the product of their dimensions.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem other_weight (T : Square (embDim H)) {s t : ℂ} (he : t ≠ s) :
    let A := letters T - (s/2) • 1
    ∃ (W : Submodule ℂ (Vec (embDim H))) (hw : Stable A W),
      finrank ℂ W + mult T t + mult T (2*s-t) = embDim H ∧
      nullity (part hw) = mult T s ∧
      finrank ℂ ((induced h T).eigenspace s) ≤
        size (part hw) false + mult T t * mult T (2*s-t) := by
  let A := letters T - (s/2) • 1
  have ha : (t-s)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr he) two_ne_zero
  obtain ⟨W,hw,_,hn,hs,hz,_⟩ := peel (stable_top A) ha
  have h₁ : nullity (factor (part (stable_top A)) ((t-s)/2)) = mult T t := by
    rw [shifted_nullity,top_inf_eq,show A = letters T - (s/2) • 1 from rfl,shift_plus]
    rfl
  have h₂ : nullity (factor (part (stable_top A)) (-((t-s)/2))) = mult T (2*s-t) := by
    rw [shifted_nullity,top_inf_eq,show A = letters T - (s/2) • 1 from rfl,shift_minus]
    rfl
  rw [h₁,h₂,finrank_top,Module.finrank_pi,Fintype.card_fin] at hn
  rw [h₁,h₂] at hs
  rw [restricted_nullity (stable_top A),top_inf_eq] at hz
  have hu : size A false ≤ size (part (stable_top A)) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective A false)
  exact ⟨W,hw,hn,hz,(eigenspace_size hd T s h).trans (hu.trans hs)⟩

theorem two_at_center (hn : embDim H = 4) (T : Square (embDim H)) (t : ℂ)
    (ht : mult T t = 2) : finrank ℂ ((induced h T).eigenspace t) ≤ 4 := by
  let A := letters T - (t/2) • 1
  have hz : nullity (part (stable_top A)) = 2 := by
    rw [restricted_nullity,top_inf_eq]
    exact ht
  have hu : size A false ≤ size (part (stable_top A)) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective A false)
  exact (eigenspace_size hd T t h).trans (hu.trans
    (form_four _ (by rw [finrank_top,Module.finrank_pi,Fintype.card_fin,hn]) hz))

end FiniteHilbert.Terminal.Quadrics
