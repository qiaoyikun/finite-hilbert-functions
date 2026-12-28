import FiniteHilbert.ProductForms
import FiniteHilbert.PolynomialLinear
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polynomial families of products of linear forms
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal

variable {H : HF} {Ω ι : Type} {x : Ω → ι → ℂ}

theorem sample_span (H : HF) :
    Submodule.span ℂ (Set.range (sample (H := H))) = ⊤ := by
  have := finiteDimensional_trunc H
  let S := Submodule.span ℂ (Set.range (sample (H := H)))
  have he : S.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    change w = 0
    apply sample_separates
    intro v
    rw [map_zero]
    exact (Submodule.mem_dualCoannihilator _).mp hw _
      (Submodule.subset_span (Set.mem_range_self v))
  change S = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S),he,
    Submodule.dualAnnihilator_bot]

theorem polynomial_of_sample {w : Ω → W H}
    (hp : ∀ v, PolyOn x (fun t ↦ sample v (w t))) (L : Dual ℂ (W H)) :
    PolyOn x (fun t ↦ L (w t)) := by
  have hm : L ∈ Submodule.span ℂ (Set.range (sample (H := H))) := by
    rw [sample_span]
    trivial
  induction hm using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨v,rfl⟩ := hl
    exact hp v
  | zero => exact PolyOn.const _ _
  | add l m _ _ hl hm => exact hl.add hm
  | smul c l _ hl => exact (PolyOn.const _ c).mul hl

theorem polynomial_factors {y : Ω → Factors H} (hy : ∀ i j, PolyOn x (fun t ↦ y t i j))
    (L : Dual ℂ (W H)) : PolyOn x (fun t ↦ L (product H (y t))) := by
  apply polynomial_of_sample (w := fun t ↦ product H (y t))
  intro v
  have h (i) : PolyOn x (fun t ↦ SymSq.dual _ (y t i) v) := by
    exact (polynomial_linear (y := fun t ↦ y t i) (hy i) (SymSq.dual _ v)).congr
      fun t ↦ SymSq.dual_symm _ _
  choose p hp using h
  refine ⟨∏ i, p i, fun t ↦ ?_⟩
  simp only [sample_product,map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ hp i t

end FiniteHilbert.Terminal
