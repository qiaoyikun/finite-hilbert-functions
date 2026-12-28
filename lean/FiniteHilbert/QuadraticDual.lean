import FiniteHilbert.CubicEvaluation
import FiniteHilbert.SignedForms

/-!
# Dual quadratic eigenvectors give balanced symmetric forms

Evaluating on products determines the functional since squares span.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {H : HF} {n : ℕ} {t : ℂ}
variable (hd : lastDegree H = 2)

include hd in
theorem product_mem (x y : Vec (embDim H)) :
    linearForm x * linearForm y ∈ Terminal.Forms H := by
  unfold Terminal.Forms
  rw [hd]
  exact (linearForm_homogeneous x).mul (linearForm_homogeneous y)

def product (x y : Vec (embDim H)) : Flow.Forms (embDim H) (lastDegree H) :=
  ⟨_,product_mem hd x y⟩

variable {hd' : 2 ≤ lastDegree H} {T : Square (embDim H)}

theorem product_action (x y : Vec (embDim H)) :
    induced hd' T (product hd x y) =
      product hd (letters T x) y + product hd x (letters T y) := by
  apply Subtype.ext
  simp only [induced_apply,product,Submodule.coe_add,Derivation.leibniz,smul_eq_mul,
    Cubic.field_on_letter]
  ring

def evaluate (f : Dual ℂ (Flow.Forms (embDim H) (lastDegree H))) :
    Bilin (Vec (embDim H)) :=
  LinearMap.mk₂ ℂ (fun x y ↦ f (product hd x y))
    (fun x y z ↦ by
      rw [← map_add]
      apply congrArg f
      have ha : linearForm (x+y) = linearForm x + linearForm y := map_add (Cubic.letter _) x y
      exact Subtype.ext (by simp only [product,Submodule.coe_add,ha,add_mul]))
    (fun c x y ↦ by
      rw [← map_smul]
      apply congrArg f
      have ha : linearForm (c • x) = c • linearForm x := map_smul (Cubic.letter _) c x
      exact Subtype.ext (by simp only [product,Submodule.coe_smul_of_tower,ha,smul_mul_assoc]))
    (fun x y z ↦ by
      rw [← map_add]
      apply congrArg f
      have ha : linearForm (y+z) = linearForm y + linearForm z := map_add (Cubic.letter _) y z
      exact Subtype.ext (by simp only [product,Submodule.coe_add,ha,mul_add]))
    (fun c x y ↦ by
      rw [← map_smul]
      apply congrArg f
      have ha : linearForm (c • y) = c • linearForm y := map_smul (Cubic.letter _) c y
      exact Subtype.ext (by simp only [product,Submodule.coe_smul_of_tower,ha,mul_smul_comm]))

theorem eval_mem (f : Module.End.eigenspace (induced hd' T).dualMap t) :
    evaluate hd f.val ∈ solutions (letters T - (t/2) • 1) false := by
  constructor
  · intro x y
    rw [show sign false = 1 by rfl,one_mul]
    change f.val (product hd y x) = f.val (product hd x y)
    exact congrArg f.val (Subtype.ext (mul_comm _ _))
  intro x y
  have he : evaluate hd f.val (letters T x) y + evaluate hd f.val x (letters T y) =
      t * evaluate hd f.val x y := by
    change f.val (product hd (letters T x) y) + f.val (product hd x (letters T y)) =
      t * f.val (product hd x y)
    rw [← map_add,← product_action (hd' := hd')]
    exact DFunLike.congr_fun (Module.End.mem_eigenspace_iff.mp f.property) _
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    smul_eq_mul]
  linear_combination he

def evalMap (T : Square (embDim H)) (t : ℂ) (h : 2 ≤ lastDegree H) :
    (Module.End.eigenspace (induced h T).dualMap t) →ₗ[ℂ]
      solutions (letters T - (t/2) • 1) false where
  toFun f := ⟨_,eval_mem hd f⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)

theorem eval_zero {f : Module.End.eigenspace (induced hd' T).dualMap t}
    (hf : evalMap hd T t hd' f = 0) : f = 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.val
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 2) = 0
    rw [sq]
    apply (DFunLike.congr_fun hg (product hd x x)).trans
    exact congrArg (fun b : solutions (letters T - (t/2) • 1) false ↦ b.val x x) hf
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact (DFunLike.congr_fun hg v).symm.trans
    (show g v.val = 0 from hspan (forms_span (H := H) v.property))

theorem eval_injective : Function.Injective (evalMap hd T t hd') := by
  intro f g he
  apply sub_eq_zero.mp
  apply eval_zero hd
  rw [map_sub,he,sub_self]

include hd in
theorem eigenspace_size (T : Square (embDim H)) (t : ℂ) (h : 2 ≤ lastDegree H) :
    finrank ℂ ((induced h T).eigenspace t) ≤ size (letters T - (t/2) • 1) false := by
  rw [← Cubic.dual_dimension]
  exact LinearMap.finrank_le_finrank_of_injective (eval_injective hd)

end FiniteHilbert.Terminal.Quadrics
