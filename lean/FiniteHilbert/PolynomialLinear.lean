import HilbertModality.PolyCoords

/-! Linear combinations of polynomial coordinates. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

theorem polynomial_linear {ι κ Ω : Type} [Fintype κ] {x : Ω → ι → ℂ} {y : Ω → κ → ℂ}
    (hy : ∀ i, PolyOn x (fun t ↦ y t i)) (L : Dual ℂ (κ → ℂ)) :
    PolyOn x (fun t ↦ L (y t)) := by
  classical
  let e := Pi.basisFun ℂ κ
  refine (PolyOn.sum (f := fun t i ↦ y t i * L (e i))
    (fun i ↦ (hy i).mul (.const _ _))).congr fun t ↦ ?_
  rw [← show L (∑ i, y t i • e i) = L (y t) from
    congrArg L (by simpa [e] using e.sum_equivFun (y t))]
  simp only [map_sum,map_smul,smul_eq_mul]

end FiniteHilbert
