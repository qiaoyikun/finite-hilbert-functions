import FiniteHilbert.QuadraticArcs

/-! Ten upper triangular entries give one symmetric form, with off-diagonal entries unscaled. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

open scoped Classical

structure Gram (R : Type) where
  a00 : R
  a01 : R
  a02 : R
  a03 : R
  a11 : R
  a12 : R
  a13 : R
  a22 : R
  a23 : R
  a33 : R
  deriving Repr

def Gram.map {R S : Type} (u : R → S) (A : Gram R) : Gram S :=
  ⟨u A.a00,u A.a01,u A.a02,u A.a03,u A.a11,
    u A.a12,u A.a13,u A.a22,u A.a23,u A.a33⟩

def Gram.form {R : Type} [CommRing R] (A : Gram R) (x y : Fin 4 → R) :=
  A.a00*x 0*y 0+A.a01*(x 0*y 1+x 1*y 0)+A.a02*(x 0*y 2+x 2*y 0)+
  A.a03*(x 0*y 3+x 3*y 0)+A.a11*x 1*y 1+A.a12*(x 1*y 2+x 2*y 1)+
  A.a13*(x 1*y 3+x 3*y 1)+A.a22*x 2*y 2+A.a23*(x 2*y 3+x 3*y 2)+A.a33*x 3*y 3

theorem Gram.symm {R : Type} [CommRing R] (A : Gram R) (x y : Fin 4 → R) :
    A.form x y = A.form y x := by
  unfold form
  ring

def Gram.bilin (A : Gram ℂ) : Product 4 ℂ :=
  LinearMap.mk₂ ℂ A.form
    (by intros; simp [form]; ring)
    (by intros; simp [form]; ring)
    (by intros; simp [form]; ring)
    (by intros; simp [form]; ring)

def Gram.system (A B : Gram ℂ) : Product 4 (Vec 2) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ![A.bilin x y,B.bilin x y])
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)

theorem Gram.system_symm (A B : Gram ℂ) (x y : Vec 4) : A.system B x y = A.system B y x := by
  change ![A.form x y,B.form x y] = ![A.form y x,B.form y x]
  rw [A.symm x y,B.symm x y]

def pencil (A B : Gram ℂ) : Projection 4 2 :=
  lift (A.system B) (A.system_symm B)

theorem tensor_pencil (A B : Gram ℂ) (x y : Vec 4) :
    tensor (pencil A B) x y = ![A.form x y,B.form x y] :=
  lift_mul _ (A.system_symm B) x y

end FiniteHilbert.Segre.Four
