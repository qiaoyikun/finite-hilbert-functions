import FiniteHilbert.OperatorRelations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! Cofactor expansion reduces a cutoff row to a smaller weighted minor. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {T : Op K n} {j k r : ℕ}

def read (u : Fin k → Col K n) (I : Fin k → Fin n) : K[X] :=
  (Matrix.of fun i b ↦ u i (I b)).det

def Bound (T : Op K n) (j r : ℕ) : Prop :=
  ∀ k ≤ n, ∀ (v : Fin k → Fin n → K) (I : Fin k → Fin n),
    X^r ∣ X^(j*(n-k)) * read (relation T ∘ v) I

theorem Bound.pure (h : Bound T j r) (hk : k ≤ n)
    (u : Fin k → Col K n) (I : Fin k → Fin n)
    (hu : ∀ i, u i ∈ Set.range (relation T)) :
    X^r ∣ X^(j*(n-k)) * read u I := by
  choose v hv using hu
  rw [show u = relation T ∘ v from (funext hv).symm]
  exact h k hk v I

theorem Bound.mixed (h : Bound T j r) (hk : k ≤ n)
    (u : Fin k → Col K n) (I : Fin k → Fin n)
    (hu : ∀ i, u i ∈ generators T j) :
    X^r ∣ X^(j*(n-k)) * read u I := by
  induction k with
  | zero => exact h.pure hk u I fun i ↦ Fin.elim0 i
  | succ k ih =>
    by_cases hp : ∀ i, u i ∈ Set.range (relation T)
    · exact h.pure hk u I hp
    push_neg at hp
    obtain ⟨i,hi⟩ := hp
    obtain ⟨z,hz⟩ := (hu i).resolve_left hi
    change (X : K[X])^j • z = u i at hz
    rw [read,Matrix.det_succ_row _ i,Finset.mul_sum]
    refine Finset.dvd_sum fun b _ ↦ ?_
    have hd := ih (by omega) (u ∘ i.succAbove) (I ∘ b.succAbove) (fun a ↦ hu _)
    apply hd.trans
    refine ⟨(-1 : K[X]) ^ (i.val + b.val) * z (I b),?_⟩
    change X^(j*(n-(k+1))) * ((-1)^_ * u i (I b) *
      read (u ∘ i.succAbove) (I ∘ b.succAbove)) = _
    rw [← hz,Pi.smul_apply,smul_eq_mul,show j*(n-k) = j*(n-(k+1))+j by
      rw [← Nat.mul_succ,show (n-(k+1)).succ = n-k by omega],pow_add]
    ring

end FiniteHilbert.PencilIndex
