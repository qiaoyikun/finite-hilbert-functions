import FiniteHilbert.PencilCoefficients
import FiniteHilbert.RegularSystems
import Mathlib.Tactic.FinCases

/-! A regular ordered pencil is recorded by a single operator. -/
noncomputable section
open Module FiniteHilbert.Congruence
namespace FiniteHilbert.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

abbrev op (h : Regular B first) := ratio h second

def line (T : End K U) (a b : K) : End K U := a • 1 + b • T

theorem line_apply (T : End K U) (x : U) :
    line T a b x = a • x + b • T x := rfl

theorem ratio_row (h : Regular B first) (l : Dual K (Rows K))
    (he : ∀ z, l z = a*z 0 + b*z 1) :
    ratio h l = line (op h) a b := by
  apply LinearMap.ext
  intro x
  apply h.ext
  intro y
  rw [ratio_spec,he,line_apply,map_add,map_smul,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,map_smul]
  unfold op
  rw [ratio_spec]
  rfl

theorem Coeff.rows (hw : Coeff w a b c d) (h : Regular B first) :
    ratio h (w.dualMap first) = line (op h) a b ∧
    ratio h (w.dualMap second) = line (op h) c d :=
  ⟨ratio_row h _ hw.1,ratio_row h _ hw.2⟩

theorem split_rows {x y : Rows K} (ha : first x = first y) (hb : second x = second y) :
    x = y := by
  funext i
  fin_cases i
  · exact ha
  exact hb

end FiniteHilbert.RegularPencil
