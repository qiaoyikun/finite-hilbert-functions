import FiniteHilbert.FourSlopes
import FiniteHilbert.PencilQuarticChart

/-! The normalized determinant and its two invariants in the conventions of the quartic diagram. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
open TerminalQuartic

def p (a : K) := 1 + 3*a^2
def q (a : K) := 1 - 9*a^2
def form (l : ℂ) : Q := ⟨1,(l+3)/4,(3*l+2)/6,l/2,0⟩

theorem product_line (x s : ℂ) :
    (form x |>.shear s).a = ∏ i, (1 + s * slopes x i) := by
  simp [form,Q.shear,Fin.prod_univ_succ,slopes]
  ring

theorem form_has (x : ℂ) :
    Has (Four.quartic.map (slopes x)).out.val (form x) := by
  refine scale_by_line (k := 1) (presented_quartic _) fun s ↦ ?_
  rw [root_value,product_line,one_mul]

theorem form_I (x : ℂ) : (form x).I = p (x-1)/12 := by
  simp only [form,Q.I,p]
  ring

theorem form_J (x : ℂ) : (form x).J = q (x-1)/216 := by
  simp only [form,Q.J,q]
  ring

theorem not_null (x : ℂ) : ¬ Null (form x) := by
  rintro ⟨h,k⟩
  rw [form_I,p] at h
  rw [form_J,q] at k
  apply one_ne_zero (α := ℂ)
  linear_combination 9*h + 54*k

end FiniteHilbert.Segre.Four.Chart
