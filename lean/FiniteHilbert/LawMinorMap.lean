import FiniteHilbert.PolynomialValueDet
import FiniteHilbert.FixedInputOrbit
import FiniteHilbert.MinorForms

/-! Regard an entire minor form as a polynomial value on the ambient law space. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module LinearMap
namespace FiniteHilbert.SymSq.Fixed

open Minors
variable {n q k : ℕ} {A B C : Projection n q}

def readEntry (q : ℕ) (x y : Vec n) : Law (n+q) →ₗ[ℂ] Forms q where
  toFun b z := z (back n q (b (left n q x) (left n q y)))
  map_add' b c := by ext; simp
  map_smul' t b := by ext; simp

theorem read_entry (A : Projection n q) (x y : Vec n) (z : Dual ℂ (Vec q)) :
    readEntry q x y (law A) z = z (tensor A x y) := by
  change z (back n q (law A (left n q x) (left n q y))) = _
  rw [law_tensor,front_left,front_left,back_right]

def readMinor (q : ℕ) (X Y : Fin k → Vec n) (b : Law (n+q)) : Forms q :=
  (Matrix.of fun i j ↦ readEntry q (X i) (Y j) b).det

theorem read_polynomial (q : ℕ) (X Y : Fin k → Vec n) :
    PolyValue (readMinor q X Y) :=
  PolyValue.det (M := fun b ↦ Matrix.of fun i j ↦ readEntry q (X i) (Y j) b)
    fun i j ↦ .linear (readEntry q (X i) (Y j))

theorem read_minor (A : Projection n q) (X Y : Fin k → Vec n) :
    readMinor q X Y (law A) = minor A X Y := by
  funext z
  let e : Forms q →+* ℂ := Pi.evalRingHom (fun _ ↦ ℂ) z
  change e (Matrix.det _) = _
  rw [e.map_det,minor]
  congr 1
  ext i j
  exact read_entry A _ _ z

end FiniteHilbert.SymSq.Fixed
