import FiniteHilbert.LocalBlockQueries

/-! A balanced pair and its neighbor isolate one power. -/
open FiniteHilbert.PencilIndex
namespace FiniteHilbert.Segre.LocalTest

variable {n m b j : ℕ} {L M : List ℕ} {mode : Bool}

def part (a : ℕ) : List ℕ := if a = 0 then [] else [a]

theorem part_pos (a : ℕ) : ∀ r ∈ part a, 0 < r := by
  unfold part
  split <;> simp
  omega

@[simp] theorem part_sum (a : ℕ) : (part a).sum = a := by
  unfold part; split <;> simp_all

@[simp] theorem part_steps (a j : ℕ) : steps (part a) j = min j a := by
  unfold part; split <;> simp_all

theorem single_power (hm : 4 ≤ m) (hd : m ≤ n) (hb : 1 ≤ b) (hs : 2*b ≤ m) :
    Contrast n m b true ([b,b] ++ part (m-2*b))
      ([b+1] ++ part (b-1) ++ part (m-2*b)) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨b,?_⟩,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with he|he
    · have : a = b := by simpa using he
      omega
    exact part_pos _ _ he
  · simp; omega
  · rw [steps_append,part_steps]; simp; omega
  · intro a ha
    rcases List.mem_append.mp ha with he|he
    · rcases List.mem_append.mp he with he|he
      · simp only [List.mem_singleton] at he; omega
      exact part_pos _ _ he
    exact part_pos _ _ he
  · simp; omega
  · simp only [steps_append,steps_cons,part_steps,steps_nil]; omega
  · simp only [steps_append,steps_cons,part_steps,steps_nil]; omega
  intro f g _ _ i _ _ hi
  simp only [readEntry,if_true,steps_append,steps_cons,part_steps,steps_nil]
  omega

end FiniteHilbert.Segre.LocalTest
