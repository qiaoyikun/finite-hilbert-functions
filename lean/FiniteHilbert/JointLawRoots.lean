import FiniteHilbert.RelativeRootLift
import FiniteHilbert.Orbit

/-! Lift the ordering of a root tuple while tracking the same law. -/
noncomputable section
open HilbertModality Module MvPolynomial Equiv
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
namespace FiniteHilbert.Segre.Collision

variable {m n : ℕ} {S : Set (Law m × Vec n)} {b : Law m} {x : Vec n}

abbrev Coeffs (m n : ℕ) := MvPolynomial (Fin n) (LawPoly m)

def atLaw (b : Law m) : LawPoly m →+* ℂ := eval (lawCoordinates b)

def atPoint (b : Law m) (x : Vec n) : Coeffs m n →+* ℂ := eval₂Hom (atLaw b) x

abbrev JointLimit (S : Set (Law m × Vec n)) (b : Law m) (x : Vec n) :=
  Joint atLaw S b x

theorem joint_lift (h : JointLimit (down S) b (elementary x)) :
    ∃ σ : Perm (Fin n), JointLimit S b (x ∘ σ) :=
  Relative.lift (fun c ↦ ⟨MvPolynomial.C c,eval_C c⟩) h

theorem point_map (b : Law m) (x : Vec n) (p : MvPolynomial (Fin n) ℂ) :
    atPoint b x (MvPolynomial.map MvPolynomial.C p) = eval x p := by
  have he : (atPoint b x).comp (MvPolynomial.map MvPolynomial.C) = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [atPoint,atLaw]
    intro i
    simp [atPoint]
  exact DFunLike.congr_fun he p

theorem joint_project (h : JointLimit S b x) {T : Set (Vec n)}
    (hs : ∀ z y, (z,y) ∈ S → y ∈ T) : BinaryForms.Limit T x := by
  intro p hp
  rw [← point_map b]
  apply h
  intro z y hy
  exact (point_map z y p).trans (hp y (hs z y hy))

end FiniteHilbert.Segre.Collision
