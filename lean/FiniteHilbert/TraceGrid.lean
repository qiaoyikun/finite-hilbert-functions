import FiniteHilbert.MomentSignature
import FiniteHilbert.MixedTrace

/-! A variable-size array with the polynomial in row zero and traces below it. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k j : ℕ}
variable {a : ℕ → K} {M : ℕ → ℕ → K} {b : ℕ → L} {G : ℕ → ℕ → L}

def pack (d n : ℕ) (a : ℕ → K) (M : ℕ → ℕ → K) : Grid K :=
  (List.ofFn fun r : Fin (n+1) ↦ a r) ::
  List.ofFn fun k : Fin n ↦
    let w := M k
    List.ofFn fun j : Fin (d+1) ↦ w j

def height (B : Grid K) := B.length - 1

def entry (B : Grid K) (k j : ℕ) := (B.getD k []).getD j 0

def column (B : Grid K) (j k : ℕ) := entry B (k+1) j

omit [Field K] in
theorem height_pack (a : ℕ → K) (M : ℕ → ℕ → K) :
    height (pack d n a M) = n := by simp [height,pack]

theorem entry_pack (a : ℕ → K) (M : ℕ → ℕ → K) (hj : j ≤ n) :
    entry (pack d n a M) 0 j = a j := by
  simp only [entry,pack,List.getD_cons_zero,List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero,Option.getD_some,List.getElem?_ofFn,dif_pos (Nat.lt_succ_of_le hj)]

theorem column_pack (a : ℕ → K) (M : ℕ → ℕ → K) (hk : k < n) (hj : j ≤ d) :
    column (pack d n a M) j k = M k j := by
  simp only [column,entry,pack,List.getD_cons_succ,List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ,List.getElem?_ofFn,dif_pos hk,dif_pos (Nat.lt_succ_of_le hj),
    Option.getD_some]

theorem send_pack (φ : K →+* L) (ha : ∀ r ≤ n, φ (a r) = b r)
    (hm : ∀ k < n, ∀ j ≤ d, φ (M k j) = G k j) :
    send φ (pack d n a M) = pack d n b G := by
  simp only [send,pack,List.map_cons,List.map_ofFn,Function.comp_def]
  congr 1
  · exact congrArg List.ofFn (funext fun i ↦ ha i (Nat.le_of_lt_succ i.isLt))
  exact congrArg List.ofFn (funext fun i ↦ congrArg List.ofFn
    (funext fun j ↦ hm i i.isLt j (Nat.le_of_lt_succ j.isLt)))

end FiniteHilbert.Moments
