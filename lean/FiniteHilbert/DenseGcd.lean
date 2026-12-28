import FiniteHilbert.DenseDivision

/-! Euclidean algorithm with a proved bound on the number of subtraction steps. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


variable [DecidableEq K]

def reduce (n : ℕ) : ℕ → Array K → Array K → Array K
  | 0, a, _ => a
  | k+1, A, B =>
    let a := get A
    let b := get B
    let r := last n a
    let s := last n b
    if a r = 0 then B else if b s = 0 then A
    else if s ≤ r then reduce n k (eliminate n r s a b) B
    else reduce n k (eliminate n s r b a) A

theorem reduce_correct {A B : Array K} (ha : Reads φ n (get A) p) (hb : Reads φ n (get B) q)
    {k : ℕ} (hk : height p + height q < k) :
    ∃ s, Reads φ n (get (reduce n k A B)) s ∧ Common p q s := by
  induction k generalizing A B p q with
  | zero => omega
  | succ k ih =>
    simp only [reduce,ha.zero_iff,hb.zero_iff]
    by_cases hp : p = 0
    · subst p
      exact ⟨q,by simpa using hb,fun _ ↦ by simp⟩
    by_cases hq : q = 0
    · subst q
      exact ⟨p,by simpa [hp] using ha,fun _ ↦ by simp⟩
    simp only [if_neg hp,if_neg hq,ha.last_eq,hb.last_eq]
    split
    · rename_i he
      have hs := step_decreases hp hq he
      obtain ⟨s,h,hc⟩ := ih (reads_eliminate ha hb hq he) hb (by omega)
      exact ⟨s,h,hc.left⟩
    rename_i he
    have hl := le_of_not_ge he
    have hs := step_decreases hq hp hl
    obtain ⟨s,h,hc⟩ := ih (reads_eliminate hb ha hp hl) ha (by omega)
    exact ⟨s,h,hc.left.symm⟩

def gcdVector (n : ℕ) (a b : ℕ → K) : Array K := reduce n (2*n+3) (save n a) (save n b)

theorem gcdVector_correct (ha : Reads φ n a p) (hb : Reads φ n b q) :
    ∃ s, Reads φ n (get (gcdVector n a b)) s ∧ Common p q s := by
  have hl := height_bound ha
  have hr := height_bound hb
  exact reduce_correct ha.save hb.save (by omega)

end FiniteHilbert.Dense
