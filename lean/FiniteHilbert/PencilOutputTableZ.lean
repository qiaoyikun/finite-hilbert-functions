import FiniteHilbert.QuadraticTableZ
import FiniteHilbert.PencilOutputs

/-! # F9 with two outputs by integral polarization

Take half the coordinate basis in the square of the radical. The two
coefficients of a product are then the integral polar differences.
-/

open HilbertModality HilbertModality.Conics
namespace FiniteHilbert.Pencils
open SymSq IntegralTable

def shapeZ (i : Fin 8) (u : Fin 3 → ℤ) : ℤ × ℤ :=
  let x := u 0
  let y := u 1
  let z := u 2
  match i.val with
    | 0 => (x*y,x^2+y^2+z^2)
    | 1 => (x*y,x^2+z^2)
    | 2 => (x*y,z^2)
    | 3 => (x*y,y^2+x*z)
    | 4 => (x^2,y^2+x*z)
    | 5 => (x*y,x*z)
    | 6 => (x^2,y^2)
    | _ => (x^2,x*y)

def unitZ (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

def difference (i : Fin 8) (a b : Fin 3) : ℤ × ℤ :=
  shapeZ i (unitZ a + unitZ b) - shapeZ i (unitZ a) - shapeZ i (unitZ b)

def outputZ (i : Fin 8) (a b : Fin 3) : Entry (Fin 2) :=
  let t := difference i a b
  term t.1 0 ++ term t.2 1

def outputTableZ (i : Fixed.pencils.Vertex) := SymSq.tableZ (outputZ i.idx)

noncomputable def halves (k : Fin 2) : Vec 2 :=
  two.symm (if k = 0 then (1/2,0) else (0,1/2))

noncomputable def castPoint (u : Fin 3 → ℤ) : Vec 3 := fun j ↦ u j
noncomputable def castOutput (x : ℤ × ℤ) : W := (x.1,x.2)

theorem cast_shape (i : Fin 8) (u : Fin 3 → ℤ) :
    castOutput (shapeZ i u) = shape i (coords (castPoint u)) := by
  change _ = shape i ((u 0 : ℂ),(u 1 : ℂ),(u 2 : ℂ))
  fin_cases i <;> simp [shapeZ, shape, castOutput]

theorem cast_unitZ (i : Fin 3) : castPoint (unitZ i) = basisVector i := by
  funext j
  simp [castPoint, unitZ, basisVector, Pi.single_apply]

theorem eval_halves (x : ℤ × ℤ) :
    (2 : ℂ) • two (eval halves (term x.1 0 ++ term x.2 1)) = castOutput x := by
  simp [halves, castOutput, Prod.smul_mk]
  constructor <;> ring

theorem outputZ_correct {A : Projection 3 2} {i : Fin 8} (h : Outputs A (shape i))
    (a b : Fin 3) : A (basis 3 s(a,b)) = eval halves (outputZ i a b) := by
  have he (u : Fin 3 → ℤ) :
      castOutput (shapeZ i u) = two (A (mul 3 (castPoint u) (castPoint u))) := by
    rw [cast_shape, ← h, LinearEquiv.symm_apply_apply]
  have hab : castPoint (unitZ a + unitZ b) = basisVector a + basisVector b := by
    rw [← cast_unitZ, ← cast_unitZ]
    ext j
    simp [castPoint]
  have hs (x y : ℤ × ℤ) : castOutput (x-y) = castOutput x - castOutput y := by
    simp [castOutput]
  apply two.injective
  apply smul_right_injective W (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only [outputZ]
  rw [eval_halves (difference i a b), difference, hs, hs, he, he, he, hab, cast_unitZ, cast_unitZ,
    ← mul_basis]
  simp only [map_add, LinearMap.add_apply, mul_symm (basisVector b) (basisVector a), two_smul]
  abel

theorem outputTableZ_correct (v : Fixed.pencils.Vertex) :
    (outputTableZ v).Represents (outputDiagram v) := by
  obtain ⟨A,ha,h,ho⟩ := output_witness v.idx
  exact SymSq.tableZ_correct (outputZ v.idx) A ha ho halves (Fintype.card_fin 2)
    (outputZ_correct h)

end FiniteHilbert.Pencils
