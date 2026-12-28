import FiniteHilbert.MomentPivot

/-! The canonical affine vector, allowing the degree to vary with the mark. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

variable [DecidableEq K]
variable {M : Array K} {a c : ℕ → Array K}

open Weights
open scoped Classical
variable {g r j : ℕ}

theorem last_step (a : ℕ → ℂ) (n : ℕ) :
    last (n+1) a = if a (n+1) = 0 then last n a else n+1 := by
  rw [last,Finset.range_add_one,Finset.sup_insert]
  change (if a (n+1) = 0 then 0 else n+1) ⊔ last n a = _
  split
  · simp
  · exact sup_eq_left.mpr ((last_le n a).trans (Nat.le_succ _))

def System.normalize (S : System d K) (a : ℕ → Array K) : ℕ → Array K → Cached (Array K)
  | 0, M => S.atDegree a 0 M
  | n+1, M => S.branch M (a (n+1)) (S.normalize a n) (S.atDegree a (n+1))

theorem Represents.normalize (h : Represents φ S u) (i : Fin d)
    (hm : val d φ (u i) M ≠ 0) (a : ℕ → Array K) (n j : ℕ) :
    val d φ (u i) (S.normalize a n M j) = canonical n (observe d φ (u i) a) j := by
  induction n generalizing M with
  | zero =>
    rw [System.normalize,h.atDegree i hm,canonical_spec,Nat.eq_zero_of_le_zero (last_le 0 _)]
  | succ n ih =>
    rw [System.normalize]
    apply h.by_cases i hm
    · intro hv N he
      change observe d φ (u i) a (n+1) = 0 at hv
      rw [ih he,canonical_spec,canonical_spec,last_step,if_pos hv]
    · intro hv N he
      change observe d φ (u i) a (n+1) ≠ 0 at hv
      rw [h.atDegree i he,canonical_spec,last_step,if_neg hv]

def System.canonical (S : System d K) (a : ℕ → Array K) : Cached (Array K) :=
  S.normalize a d (const d 1)

theorem Represents.canonical (h : Represents φ S u) (i : Fin d) (a : ℕ → Array K) (j : ℕ) :
    val d φ (u i) (S.canonical a j) = Dense.canonical d (observe d φ (u i) a) j := by
  apply h.normalize
  rw [val_const (by have := i.isLt; omega),map_one]
  exact one_ne_zero

end FiniteHilbert.Moments
