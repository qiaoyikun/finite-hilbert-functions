import FiniteHilbert.MomentBranch

/-! Local reasoning inside each branch of a root test. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

variable [DecidableEq K]
variable {M : Array K} {a c : ℕ → Array K}

theorem Represents.by_cases (h : Represents φ S u) (i : Fin d)
    {f g : Array K → Cached (Array K)} {j : ℕ}
    (hm : val d φ (u i) M ≠ 0)
    (hf : val d φ (u i) A = 0 → ∀ N, val d φ (u i) N ≠ 0 → val d φ (u i) (f N j) = z)
    (hg : val d φ (u i) A ≠ 0 → ∀ N, val d φ (u i) N ≠ 0 → val d φ (u i) (g N j) = z) :
    val d φ (u i) (S.branch M A f g j) = z := by
  rw [h.branch i hm]
  split
  · rename_i hv
    apply hf hv
    rw [h.mul,h.zeroMask,if_pos hv,mul_one]
    exact hm
  · rename_i hv
    apply hg hv
    rw [val_minus,h.mul,h.zeroMask,if_neg hv,mul_zero,sub_zero]
    exact hm

end FiniteHilbert.Moments
