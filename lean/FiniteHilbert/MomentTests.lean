import FiniteHilbert.MomentInverse

/-! Zero tests and powers on root values. An identically zero branch can be skipped. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

variable [DecidableEq K]

def System.allZero (S : System d K) (A : Array K) : Bool :=
  decide (last d (get (S.image A)) = 0)

theorem Represents.allZero (h : Represents φ S u) (A : Array K) :
    S.allZero A = true ↔ ∀ i, val d φ (u i) A = 0 := by
  rw [System.allZero,decide_eq_true_eq,(h.reads A).last_eq]
  constructor
  · intro h0 i
    change values φ u A i = 0
    by_contra hn
    have e := vanish_nonzero _ i hn h0.le
    simp [constant_coeff] at e
  · intro h0
    have e : values φ u A = fun _ ↦ 0 := funext h0
    simp [e,characteristic]

def System.zeroMask (S : System d K) (A : Array K) : Array K :=
  minus d (const d 1) (S.mul A (S.inv A))

open scoped Classical in
theorem Represents.zeroMask (h : Represents φ S u) (i : Fin d) (A : Array K) :
    val d φ (u i) (S.zeroMask A) = if val d φ (u i) A = 0 then 1 else 0 := by
  rw [System.zeroMask,val_minus,val_const (by have := i.isLt; omega),h.mul,h.inv,map_one]
  split <;> simp [*]

def System.zpow (S : System d K) (A : Array K) : ℤ → Array K
  | .ofNat n => S.pow A n
  | .negSucc n => S.pow (S.inv A) (n+1)

theorem Represents.zpow (h : Represents φ S u) (i : Fin d) (A : Array K) (n : ℤ) :
    val d φ (u i) (S.zpow A n) = val d φ (u i) A ^ n := by
  cases n <;> simp [System.zpow,h.pow,h.inv,inv_pow,zpow_negSucc]

end FiniteHilbert.Moments
