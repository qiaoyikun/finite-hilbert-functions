import FiniteHilbert.MomentBranch
import FiniteHilbert.DenseCanonical

/-! Ordinary polynomial translation and centering at a fixed degree on a branch. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

variable {M : Array K} {a c : ℕ → Array K}

noncomputable def observe (d : ℕ) (φ : K →+* ℂ) (z : ℂ) (a : ℕ → Array K) : ℕ → ℂ :=
  fun j ↦ val d φ z (a j)

def System.shift (S : System d K) (r : ℕ) (a : ℕ → Array K) (t : Array K) : Cached (Array K) :=
  let powers := memo r (S.pow t)
  memo r fun j ↦ sum d (fun k ↦
    scale d (k.choose j : K) (S.mul (a k) (powers (k-j)))) (r+1)

theorem Represents.shift (h : Represents φ S u) (i : Fin d) (r : ℕ) (a : ℕ → Array K)
    (t : Array K) (j : ℕ) :
    val d φ (u i) (S.shift r a t j) =
      shifted r (observe d φ (u i) a) (val d φ (u i) t) j := by
  have hd : 0 < d := by have := i.isLt; omega
  simp only [System.shift,memo_eq,val_sum hd,shifted,observe,val_scale,map_natCast,h.mul,h.pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq K]

def System.center (S : System d K) (r : ℕ) (a : ℕ → Array K) : Cached (Array K) :=
  let b := S.inv (a r)
  let t := scale d (-(r : K)⁻¹) (S.mul (a (r-1)) b)
  let f := S.shift r a t
  memo r fun j ↦ S.mul (f (r-j)) b

theorem Represents.center (h : Represents φ S u) (i : Fin d) (r : ℕ) (a : ℕ → Array K) :
    observe d φ (u i) (S.center r a) = centeredCoeff r (observe d φ (u i) a) := by
  funext j
  simp only [System.center,memo_eq,observe,h.mul,h.inv,h.shift,val_scale,map_neg,map_inv₀,
    map_natCast,centeredCoeff,translation,div_eq_mul_inv,mul_inv_rev]
  congr 2
  ring

end FiniteHilbert.Moments
