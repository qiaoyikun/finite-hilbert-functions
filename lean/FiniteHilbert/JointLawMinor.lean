import FiniteHilbert.JointLawRoots
import FiniteHilbert.FixedRange
import FiniteHilbert.LocalRestriction

/-! Use the full polynomial in the pencil variable, with the law entries as coefficients. -/
noncomputable section
open HilbertModality Module Equiv Polynomial
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Collision

open scoped Classical ENat
open SymSq.Minors
variable {n k : ℕ} {A : Projection n 2}

def component (x y : Vec n) (i : Fin 2) : LawPoly (n+2) :=
  (law_linear ((LinearMap.proj i).comp (Fixed.readProduct 2 x y))).choose

theorem component_value (x y : Vec n) (i : Fin 2) :
    atLaw (law A) (component x y i) = tensor A x y i := by
  have he := (law_linear ((LinearMap.proj i).comp (Fixed.readProduct 2 x y))).choose_spec (law A)
  simp only [LinearMap.comp_apply,LinearMap.proj_apply,Fixed.read_product] at he
  exact he.symm

def variableEntry (x y : Vec n) : Polynomial (Coeffs (n+2) n) :=
  Polynomial.X * Polynomial.C (MvPolynomial.C (component x y 0)) -
    Polynomial.C (MvPolynomial.C (component x y 1))

def variableMinor (I J : Fin k → Vec n) : Polynomial (Coeffs (n+2) n) :=
  (Matrix.of fun i j ↦ variableEntry (I i) (J j)).det

theorem variable_eval (A : Projection n 2) (u : Vec n) (I J : Fin k → Vec n) :
    evalLine ((variableMinor I J).map (atPoint (law A) u)) =
      restrictLine (Minors.minor A I J) := by
  funext z
  let f := (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (atPoint (law A) u))
  change f (Matrix.det _) = (Matrix.of fun i j ↦ point z (-1) (tensor A (I i) (J j))).det
  refine (RingHom.map_det f (Matrix.of fun i j ↦ variableEntry (I i) (J j))).trans ?_
  congr 1
  ext i j
  change f (variableEntry (I i) (J j)) = _
  simp [f,variableEntry,atPoint,component_value,point_apply,sub_eq_add_neg]
  exact mul_comm _ _

end FiniteHilbert.Segre.Collision
