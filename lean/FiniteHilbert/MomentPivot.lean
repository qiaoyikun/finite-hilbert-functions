import FiniteHilbert.MomentCenter
import FiniteHilbert.MomentBranchRule

/-! The weighted Bézout pivot computed simultaneously on all active marks. -/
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

def System.finish (S : System d K) (c : ℕ → Array K) (r g : ℕ) (b : Array K) :
    Cached (Array K) :=
  let y := S.inv b
  memo d fun j ↦ if j ≤ r then S.mul (c (r-j)) (S.pow y ((r-j)/g)) else const d 0

theorem Represents.finish (h : Represents φ S u) (i : Fin d)
    (hb : pivot (observe d φ (u i) c) r = (g,val d φ (u i) A)) (j : ℕ) :
    val d φ (u i) (S.finish c r g A j) =
      if j ≤ r then coordinate r (observe d φ (u i) c) (r-j) else 0 := by
  have hd : 0 < d := by have := i.isLt; omega
  simp only [System.finish,memo_eq,coordinate,hb]
  split
  · rw [h.mul,h.pow,h.inv,inv_pow,← div_eq_mul_inv]
    rfl
  · rw [val_const hd,map_zero]

def System.scan (S : System d K) (c : ℕ → Array K) (r : ℕ) :
    ℕ → ℕ → ℕ → Array K → Array K → Cached (Array K)
  | 0, _, g, b, _ => S.finish c r g b
  | n+1, k, g, b, M =>
    let v := c (k+1)
    S.branch M v
      (S.scan c r n (k+1) g b)
      (fun N ↦
        let w := S.mul (S.zpow b (g.gcdA (k+1))) (S.zpow v (g.gcdB (k+1)))
        S.scan c r n (k+1) (g.gcd (k+1)) w N)


theorem Represents.scan (h : Represents φ S u) (i : Fin d)
    (hn : k+n = r) (hm : val d φ (u i) M ≠ 0)
    (hb : pivot (observe d φ (u i) c) k = (g,val d φ (u i) A)) (j : ℕ) :
    val d φ (u i) (S.scan c r n k g A M j) =
      if j ≤ r then coordinate r (observe d φ (u i) c) (r-j) else 0 := by
  induction n generalizing k g A M with
  | zero =>
    rw [System.scan]
    apply h.finish
    exact (show k = r by omega) ▸ hb
  | succ n ih =>
    rw [System.scan]
    apply h.by_cases i hm
    · intro hv N he
      apply ih (by omega) he
      rw [pivot,hb]
      simp [observe,hv]
    · intro hv N he
      apply ih (by omega) he
      rw [pivot,hb,h.mul,h.zpow,h.zpow]
      simp [observe,hv]

def System.atDegree (S : System d K) (a : ℕ → Array K) (r : ℕ) (M : Array K) :
    Cached (Array K) :=
  S.scan (S.center r a) r r 0 0 (const d 1) M

theorem Represents.atDegree (h : Represents φ S u) (i : Fin d)
    (hm : val d φ (u i) M ≠ 0) (a : ℕ → Array K) (r j : ℕ) :
    val d φ (u i) (S.atDegree a r M j) =
      if j ≤ r then coordinate r (centeredCoeff r (observe d φ (u i) a)) (r-j) else 0 := by
  rw [System.atDegree,← h.center]
  apply h.scan _ (Nat.zero_add _) hm
  rw [pivot,val_const (by have := i.isLt; omega),map_one]

end FiniteHilbert.Moments
