import FiniteHilbert.SecondCancellation
import FiniteHilbert.SumPresentations

/-! Evaluation of the moving vectors at every shift, including beyond a chain end. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

abbrev Chains (p q : ℕ) := Vec p × Vec q

def original (p q : ℕ) (t : ℂ) : Form (Chains p q) :=
  sumForm (hankel p (longMoment p t)) (hankel q (correction p q t))

def nilPair (p q : ℕ) : End ℂ (Chains p q) :=
  (step ℂ p).prodMap (step ℂ q)

theorem nil_apply (p q d : ℕ) (x : Chains p q) :
    (nilPair p q ^ d) x = ((step ℂ p ^ d) x.1,(step ℂ q ^ d) x.2) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [pow_succ',End.mul_apply,ih]; rfl

theorem cross_left (p q : ℕ) (ht : t ≠ 0) (i j : ℕ) :
    hankel p (longMoment p t) (shifted p (shear (p-q) t) i) (atom p j) =
      crossMoment p q t (i+j) := by
  rw [shifted_left,← conv_long p q ht,conv]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [hankel_atoms (long_support p t),Nat.add_right_comm i]

theorem short_entry (hq : q ≤ p) (ht : t ≠ 0) (i j : ℕ) :
    original p q t (shifted p (shear (p-q) t) i,atom q i)
      (shifted p (shear (p-q) t) j,atom q j) = shortMoment p q t (i+j) := by
  rw [original,sum_apply,← conv_cross hq ht]
  refine congrArg₂ (· + ·) ?_ (hankel_atoms (correction_support p q t) i j)
  rw [shifted_left,conv]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [atom_shifted (long_support p t),conv_long p q ht,Nat.add_right_comm i]

end FiniteHilbert.Segre.Deformation
