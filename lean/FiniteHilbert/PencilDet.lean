import FiniteHilbert.PencilTests

/-! The binary determinant cubic of a pencil and its multiple roots. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module Matrix
namespace FiniteHilbert.Pencils

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def columns (x : Fin 3 → V) : Mat :=
  Matrix.of fun i j ↦ ![(x j).1,(x j).2.1,(x j).2.2] i

def gram (a b : ℂ) (P : Pair) : Mat :=
  Matrix.of fun i j ↦ polar a b (![X,Y,Z] i) (![X,Y,Z] j) P

def detAt (a b : ℂ) (P : Pair) := (gram a b P).det

theorem det_poly (a b : ℂ) : Test (detAt a b) := by
  constructor
  intro m F h
  exact PolyOn.det (M := fun z ↦ gram a b (F z))
    fun i j ↦ (polar_poly a b (![X,Y,Z] i) (![X,Y,Z] j)).poly h

private theorem gram_eq (i : Fin 8) (a b : ℂ) (x : Fin 3 → V) :
    Matrix.of (fun j k ↦ polar a b (x j) (x k) (shape i)) =
      (columns x)ᵀ * gram a b (shape i) * columns x := by
  apply Matrix.ext
  intro j k
  fin_cases i <;> simp [columns,Matrix.mul_apply,Fin.sum_univ_three,gram,polar,form,
    X,Y,Z,shape,Prod.mk_add_mk] <;> ring

theorem det_weak (i : Fin 8) {R : Pair} (h : Weak (shape i) R) :
    ∃ p q r s l : ℂ, ∀ a b, detAt a b R =
      l * detAt (a*p+b*q) (a*r+b*s) (shape i) := by
  obtain ⟨g,k,h⟩ := h
  let x := fun j : Fin 3 ↦ g (![X,Y,Z] j)
  refine ⟨(k (1,0)).1,(k (1,0)).2,(k (0,1)).1,(k (0,1)).2,(columns x).det^2,?_⟩
  intro a b
  let A := a*(k (1,0)).1+b*(k (1,0)).2
  let B := a*(k (0,1)).1+b*(k (0,1)).2
  have he (v) : form a b v R = form A B (g v) (shape i) := by
    rw [form,h,out]
    unfold form A B
    ring
  have hm : gram a b R = (columns x)ᵀ * gram A B (shape i) * columns x := by
    rw [← gram_eq]
    apply Matrix.ext
    intro j k'
    simp only [gram,Matrix.of_apply,polar,he,map_add,x]
  change (gram a b R).det = _ * (gram A B (shape i)).det
  rw [hm,det_mul,det_mul,det_transpose]
  ring

theorem det_shape (i : Fin 8) (a b : ℂ) :
    detAt a b (shape i) = if i = 0 then 2*b*(4*b^2-a^2)
      else if i = 1 ∨ i = 2 then -2*b*a^2 else if i = 3 ∨ i = 4 then -2*b^3 else 0 := by
  have hx : ![X,Y,Z] 2 = Z := rfl
  fin_cases i <;> simp only [detAt,Matrix.det_fin_three,gram,Matrix.of_apply,hx] <;>
    norm_num [polar,form,shape,X,Y,Z,Fin.ext_iff,Fin.val_ofNat] <;> ring

/-- The following four entries are twice the coefficients of the binary cubic. -/
def a3 (P : Pair) := 2*detAt 1 0 P
def b3 (P : Pair) := detAt 1 1 P - detAt 1 (-1) P - 2*detAt 0 1 P
def c3 (P : Pair) := detAt 1 1 P + detAt 1 (-1) P - 2*detAt 1 0 P
def d3 (P : Pair) := 2*detAt 0 1 P

theorem a3_poly : Test a3 := (Test.const _).mul (det_poly _ _)
theorem b3_poly : Test b3 := ((det_poly 1 1).sub (det_poly 1 (-1))).sub
  ((Test.const 2).mul (det_poly 0 1))
theorem c3_poly : Test c3 := ((det_poly 1 1).add (det_poly 1 (-1))).sub
  ((Test.const 2).mul (det_poly 1 0))
theorem d3_poly : Test d3 := (Test.const _).mul (det_poly _ _)

def disc (P : Pair) := b3 P ^ 2 * c3 P ^ 2 - 4*a3 P*c3 P ^ 3 - 4*b3 P ^ 3*d3 P -
  27*a3 P ^ 2*d3 P ^ 2 + 18*a3 P*b3 P*c3 P*d3 P

def hess (P : Pair) := b3 P ^ 2 - 3*a3 P*c3 P

theorem disc_poly : Test disc :=
  (((((b3_poly.pow 2).mul (c3_poly.pow 2)).sub
    (((Test.const 4).mul a3_poly).mul (c3_poly.pow 3))).sub
    (((Test.const 4).mul (b3_poly.pow 3)).mul d3_poly)).sub
    (((Test.const 27).mul (a3_poly.pow 2)).mul (d3_poly.pow 2))).add
    (((((Test.const 18).mul a3_poly).mul b3_poly).mul c3_poly).mul d3_poly)

theorem hess_poly : Test hess :=
  (b3_poly.pow 2).sub (((Test.const 3).mul a3_poly).mul c3_poly)


theorem multiple {i : Fin 8} (hi : i ≠ 0) {R : Pair} (h : Weak (shape i) R) :
    ∃ p q r s : ℂ, ∀ a b, detAt a b R = (a*p+b*q)^2*(a*r+b*s) := by
  obtain ⟨p,q,r,s,l,h⟩ := det_weak i h
  simp only [det_shape,if_neg hi] at h
  by_cases h1 : i = 1 ∨ i = 2
  · refine ⟨p,q,-2*l*r,-2*l*s,fun a b ↦ ?_⟩
    rw [h,if_pos h1]
    ring
  by_cases h2 : i = 3 ∨ i = 4
  · refine ⟨r,s,-2*l*r,-2*l*s,fun a b ↦ ?_⟩
    rw [h,if_neg h1,if_pos h2]
    ring
  exact ⟨0,0,0,0,fun a b ↦ by simp [h,h1,h2]⟩

theorem triple {i : Fin 8} (hi : 3 ≤ i.val) {R : Pair} (h : Weak (shape i) R) :
    ∃ r s l : ℂ, ∀ a b, detAt a b R = l*(a*r+b*s)^3 := by
  obtain ⟨p,q,r,s,l,h⟩ := det_weak i h
  simp only [det_shape,if_neg (show i ≠ 0 by omega),
    if_neg (show ¬(i = 1 ∨ i = 2) by omega)] at h
  by_cases h2 : i = 3 ∨ i = 4
  · refine ⟨r,s,-2*l,fun a b ↦ ?_⟩
    rw [h,if_pos h2]
    ring
  exact ⟨0,0,0,fun a b ↦ by simp [h,h2]⟩

theorem disc_test : Separates disc [1,2,3,4,5,6,7] [0] := by
  refine ⟨disc_poly,?_,?_⟩
  · intro i hi R hR
    have hi' : i ≠ 0 := by rintro rfl; revert hi; decide
    obtain ⟨p,q,r,s,h⟩ := multiple hi' hR
    have ha : a3 R = 2*p^2*r := by rw [a3,h];ring
    have hb : b3 R = 2*(p^2*s+2*p*q*r) := by simp only [b3,h];ring
    have hc : c3 R = 2*(2*p*q*s+q^2*r) := by simp only [c3,h];ring
    have hd : d3 R = 2*q^2*s := by rw [d3,h];ring
    rw [disc,ha,hb,hc,hd]
    ring
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  norm_num [disc,a3,b3,c3,d3,det_shape]

theorem hess_test : Separates hess [3,4,5,6,7] [1,2] := by
  refine ⟨hess_poly,?_,?_⟩
  · intro i hi R hR
    have ht : ∀ j : Fin 8, j ∈ [3,4,5,6,7] → 3 ≤ j.val := by decide
    obtain ⟨r,s,l,h⟩ := triple (ht i hi) hR
    simp only [hess,a3,b3,c3,h]
    ring
  intro j hj
  simp at hj
  rcases hj with rfl|rfl <;> norm_num [hess,a3,b3,c3,det_shape,Fin.ext_iff,Fin.val_ofNat]

theorem singular_test : Separates (detAt 1 1) [5,6,7] [3,4] := by
  refine ⟨det_poly _ _,?_,?_⟩
  · intro i hi R hR
    have ht : ∀ j : Fin 8, j ∈ [5,6,7] → 5 ≤ j.val := by decide
    have hh := ht i hi
    obtain ⟨p,q,r,s,l,h⟩ := det_weak i hR
    rw [h,det_shape,if_neg (by omega),if_neg (by omega),if_neg (by omega),mul_zero]
  intro j hj
  simp at hj
  rcases hj with rfl|rfl <;> norm_num [det_shape,Fin.ext_iff,Fin.val_ofNat]

end FiniteHilbert.Pencils
