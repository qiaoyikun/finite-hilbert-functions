import FiniteHilbert.Calculator
import Mathlib.Data.Nat.Digits.Defs

/-!
# Reading numerical labels

We use the decimal characters produced by Lean's own `toString`.
A nondigit after the first index suffices to recognize its end.
-/

namespace FiniteHilbert.Calculator.Decimal

private def step (n : ℕ) (c : Char) := n*10 + (c.toNat - '0'.toNat)

private theorem digit (n : ℕ) (hn : n < 10) :
    n.digitChar.isDigit = true ∧ n.digitChar.toNat - '0'.toNat = n :=
  (show ∀ i : Fin 10, i.val.digitChar.isDigit = true ∧
    i.val.digitChar.toNat - '0'.toNat = i.val by decide) ⟨n,hn⟩

private theorem step_mod (n : ℕ) : step (n/10) (n%10).digitChar = n := by
  rw [step,(digit _ (Nat.mod_lt n (by decide : 0 < 10))).2]
  omega

private theorem decode {n m : ℕ} (h : n < m) (s : List Char) :
    (Nat.toDigitsCore 10 m n s).foldl step 0 = s.foldl step n := by
  induction m generalizing n s with
  | zero => omega
  | succ m ih =>
    simp only [Nat.toDigitsCore]
    split
    · rename_i hn
      have he := step_mod n
      rw [hn] at he
      rw [List.foldl_cons,he]
    rw [ih (show n/10 < m by omega),List.foldl_cons,step_mod]

private theorem all_digits (n m : ℕ) (s : List Char) (h : ∀ c ∈ s, Char.isDigit c = true) :
    ∀ c ∈ Nat.toDigitsCore 10 m n s, Char.isDigit c = true := by
  induction m generalizing n s with
  | zero => exact h
  | succ m ih =>
    have hs : ∀ c ∈ (n%10).digitChar :: s, Char.isDigit c = true :=
      List.forall_mem_cons.mpr ⟨(digit _ (Nat.mod_lt n (by decide : 0 < 10))).1,h⟩
    simp only [Nat.toDigitsCore]
    split
    · exact hs
    exact ih _ _ hs

theorem digits_injective : Function.Injective (Nat.toDigits 10) := by
  intro m n h
  have he := congrArg (fun l : List Char ↦ l.foldl step 0) h
  change (Nat.toDigitsCore 10 (m+1) m []).foldl step 0 =
    (Nat.toDigitsCore 10 (n+1) n []).foldl step 0 at he
  simpa only [decode (Nat.lt_succ_self _),List.foldl_nil] using he

theorem injective : Function.Injective (toString : ℕ → String) :=
  fun _ _ h ↦ digits_injective (congrArg String.data h)

private theorem take (n : ℕ) (c : Char) (hc : c.isDigit = false) (s : List Char) :
    (Nat.toDigits 10 n ++ c :: s).takeWhile Char.isDigit = Nat.toDigits 10 n := by
  rw [Nat.toDigits,List.takeWhile_append_of_pos (all_digits n (n+1) [] (by simp))]
  simp [hc]

theorem split {m n : ℕ} {c : Char} {s t : List Char} (hc : c.isDigit = false)
    (h : Nat.toDigits 10 m ++ c :: s = Nat.toDigits 10 n ++ c :: t) :
    m = n ∧ s = t := by
  have he := congrArg (List.takeWhile Char.isDigit) h
  rw [take _ _ hc,take _ _ hc] at he
  rw [he] at h
  exact ⟨digits_injective he,(List.cons.inj (List.append_cancel_left h)).2⟩

end FiniteHilbert.Calculator.Decimal
