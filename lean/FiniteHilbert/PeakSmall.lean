import FiniteHilbert.PeakForms
import FiniteHilbert.AllFunctions
import FiniteHilbert.CalculatorCorrect

/-! Exhaustive checks of all admissible inputs at lengths zero to six. -/

open HilbertModality
namespace FiniteHilbert.Length.Maxima
open Calculator

structure Result where
  maximum : ℕ
  forms : List Pattern
  deriving DecidableEq, Repr

def Result.winners (r : Result) : List HF := r.forms.map Pattern.expand

def small (k : Kind) : ℕ → Result
  | 1 => ⟨k.get (1,0),[⟨[1],0,0⟩]⟩
  | 2 => ⟨k.get (1,0),[⟨[1,1],0,0⟩]⟩
  | 3 => ⟨k.get (1,0),[⟨[1,1,1],0,0⟩,⟨[1,2],0,0⟩]⟩
  | 4 => ⟨k.get (2,1),[⟨[1,2,1],0,0⟩]⟩
  | 5 => ⟨k.get (3,2),[⟨[1,3,1],0,0⟩]⟩
  | 6 => ⟨k.get (8,9),[⟨[1,3,2],0,0⟩]⟩
  | _ => ⟨0,[]⟩

/-- The small cases are checked on the entire list of admissible functions,
using the decidable counts of the verified diagram calculator. -/
private theorem verify (k : Kind) (l : ℕ) (hl : l ≤ 6) :
    let r := small k l
    (∀ H ∈ admissible l, k.get ((counts? H).getD (0,0)) ≤ r.maximum ∧
      (k.get ((counts? H).getD (0,0)) = r.maximum ↔ H ∈ r.winners)) ∧
    (∀ H ∈ r.winners, H ∈ admissible l) ∧ r.winners.Nodup ∧
    r.forms.length = (if l = 0 then 0 else if l = 3 then 2 else 1) := by
  interval_cases l <;> cases k <;> decide

variable {l : ℕ} {H : HF} (k : Kind)

theorem read_size (h : H ∈ functions l) : (counts? H).getD (0,0) = size H := by
  obtain ⟨⟨hn,hf⟩,_⟩ := mem_functions.mp h
  rw [(counts?_correct H (size H)).mpr ⟨hn,hf,rfl⟩]
  rfl

theorem small_upper (hl : l ≤ 6) (h : H ∈ functions l) :
    k.get (size H) ≤ (small k l).maximum ∧
      (k.get (size H) = (small k l).maximum ↔ H ∈ (small k l).winners) := by
  rw [← read_size h]
  exact (verify k l hl).1 H (all_small hl ▸ h)

theorem small_correct (hl : l ≤ 6) :
    H ∈ (small k l).winners ↔ H ∈ functions l ∧ k.get (size H) = (small k l).maximum := by
  constructor
  · intro h
    have hs : H ∈ functions l := by
      rw [all_small hl]
      exact (verify k l hl).2.1 H h
    exact ⟨hs,(small_upper k hl hs).2.mpr h⟩
  exact fun ⟨hs,he⟩ ↦ (small_upper k hl hs).2.mp he

theorem small_list (hl : l ≤ 6) :
    (small k l).winners.Nodup ∧
    (small k l).forms.length = (if l = 0 then 0 else if l = 3 then 2 else 1) :=
  (verify k l hl).2.2

end FiniteHilbert.Length.Maxima
