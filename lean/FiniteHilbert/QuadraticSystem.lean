import FiniteHilbert.JordanRows
import FiniteHilbert.TwoStepDual
import FiniteHilbert.QuadraticDual

/-!
# The second dual kernel on quadrics supplies a symmetric system
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Terminal.Flow
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
variable (T : Square (embDim H)) (t : ℂ)

abbrev Space := pairDual (induced h T) t t

def initial : Space h T t →ₗ[ℂ] Bilin (Vec (embDim H)) where
  toFun f := evaluate hd f.val
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

def derivative : Space h T t →ₗ[ℂ] Bilin (Vec (embDim H)) where
  toFun f := evaluate hd (f.val.comp (induced h T - t • 1))
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem eval_rule (f : Dual ℂ (Flow.Forms (embDim H) (lastDegree H)))
    (x y : Vec (embDim H)) :
    evaluate hd f ((letters T - (t/2) • 1) x) y +
    evaluate hd f x ((letters T - (t/2) • 1) y) =
      evaluate hd (f.comp (induced h T - t • 1)) x y := by
  have he : evaluate hd (f.comp (induced h T - t • 1)) x y =
      evaluate hd f (letters T x) y + evaluate hd f x (letters T y) -
        t * evaluate hd f x y := by
    change f ((induced h T - t • 1) (product hd x y)) =
      f (product hd (letters T x) y) + f (product hd x (letters T y)) - t * f (product hd x y)
    rw [LinearMap.sub_apply,product_action,LinearMap.smul_apply,Module.End.one_apply,map_sub,
      map_add,map_smul,smul_eq_mul]
  rw [he]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    smul_eq_mul]
  ring

theorem system (f : Space h T t) :
    System (letters T - (t/2) • 1) (initial hd h T t f) (derivative hd h T t f) := by
  constructor
  · intro x y
    exact congrArg f.val (show product hd x y = product hd y x from Subtype.ext (mul_comm _ _))
  · intro x y
    exact congrArg (f.val.comp (induced h T - t • 1))
      (show product hd x y = product hd y x from Subtype.ext (mul_comm _ _))
  · exact eval_rule hd h T t f.val
  intro x y
  exact (eval_rule hd h T t (f.val.comp (induced h T - t • 1)) x y).trans
    (DFunLike.congr_fun (LinearMap.mem_ker.mp f.property) (product hd x y))

theorem initial_zero (f : Space h T t) (hf : ∀ x y, initial hd h T t f x y = 0) :
    f = 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.val
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 2) = 0
    rw [sq]
    exact (DFunLike.congr_fun hg (product hd x x)).trans (hf x x)
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact (DFunLike.congr_fun hg v).symm.trans
    (show g v.val = 0 from hspan (forms_span (H := H) v.property))

include hd in
theorem quadratic_bound {hs : Stable (letters T - (t/2) • 1) ⊤} (F : Family hs) :
    2*(finrank ℂ ((induced h T).eigenspace t) + remainder (induced h T) t t) ≤ cost F := by
  rw [← probe_dimension]
  exact dimension (system hd h T t) F (initial_zero hd h T t)

end FiniteHilbert.Terminal.Quadrics.Strings
