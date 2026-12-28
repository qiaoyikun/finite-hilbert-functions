import FiniteHilbert.QuadraticDual
import FiniteHilbert.TwoStepDual
import FiniteHilbert.CyclicPairRule

/-!
# The second-order equation on products of letters
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {H : HF} {n : ℕ} {t : ℂ}
variable (hd : lastDegree H = 2)

variable {h : 2 ≤ lastDegree H} {T : Square (embDim H)} {s : ℂ}

theorem pair_equation (f : pairDual (induced h T) t s)
    (x y : Vec (embDim H)) (hx : evaluate hd f.val x y = 0)
    (ha : evaluate hd f.val (letters T x) y = 0)
    (hb : evaluate hd f.val x (letters T y) = 0) :
    evaluate hd f.val (letters T (letters T x)) y +
      2 * evaluate hd f.val (letters T x) (letters T y) +
      evaluate hd f.val x (letters T (letters T y)) = 0 := by
  have h₁ : f.val ((induced h T) (product hd x y)) = 0 := by
    rw [product_action,map_add]
    exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
  have he := probe_zero f (product hd x y) hx h₁
  change f.val (induced h T (induced h T (product hd x y))) = 0 at he
  rw [product_action,map_add,product_action,product_action,map_add,map_add,map_add] at he
  change f.val (product hd (letters T (letters T x)) y) +
    2*f.val (product hd (letters T x) (letters T y)) +
    f.val (product hd x (letters T (letters T y))) = 0
  linear_combination he

def rowMap (T : Square (embDim H)) (t s : ℂ) (h : 2 ≤ lastDegree H)
    (v : Vec (embDim H)) :
    pairDual (induced h T) t s →ₗ[ℂ] Dual ℂ (Vec (embDim H)) where
  toFun f := evaluate hd f.val v
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

theorem row_zero {v : Vec (embDim H)} (hv : Cubic.Cyclic (letters T) v)
    {f : pairDual (induced h T) t s} (hf : rowMap hd T t s h v f = 0) :
    f = 0 := by
  have hs (x y) : evaluate hd f.val y x = evaluate hd f.val x y :=
    congrArg f.val (show product hd y x = product hd x y from Subtype.ext (mul_comm _ _))
  have hr := row_kills hv (evaluate hd f.val) hs (pair_equation hd f)
    (fun x ↦ DFunLike.congr_fun hf x)
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.val
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 2) = 0
    rw [sq]
    exact (DFunLike.congr_fun hg (product hd x x)).trans (hr x x)
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  exact (DFunLike.congr_fun hg w).symm.trans
    (show g w.val = 0 from hspan (forms_span (H := H) w.property))

include hd in
theorem cyclic_pair (h : 2 ≤ lastDegree H) (T : Square (embDim H))
    (hc : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1) (t s : ℂ) :
    finrank ℂ ((induced h T).eigenspace t) + remainder (induced h T) t s ≤ embDim H := by
  obtain ⟨v,hv⟩ := Cubic.cyclic hc
  have hi : Function.Injective (rowMap hd T t s h v) := by
    intro f g he
    apply sub_eq_zero.mp
    apply row_zero hd hv
    rw [map_sub,he,sub_self]
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_fin] at he
  rwa [← probe_dimension]

end FiniteHilbert.Terminal.Quadrics
