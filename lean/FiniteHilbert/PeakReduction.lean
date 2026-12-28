import FiniteHilbert.PeakForms

/-! Every other row is beaten in both statistics by the same candidate. -/

open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length.Maxima
open Family

variable {l : ℕ} {H : HF}

def Beaten (l : ℕ) (w : ℕ × ℕ) : Prop :=
  ∃ c : Family, c.Allowed l ∧ w.1 < (c.numbers l).1 ∧ w.2 < (c.numbers l).2

theorem by_tail {w : ℕ × ℕ} (hv : w.1 < 18) (he : w.2 < 31) : Beaten l w :=
  ⟨tail,trivial,hv,he⟩

/-- Applies to the chains and the one-step binary tail. -/
theorem linear {w : ℕ × ℕ} (hv : w.1+2 ≤ l ∨ w.1+1 ≤ l ∧ l%2 = 0)
    (he : 2*w.2+8 ≤ 3*l) : Beaten l w := by
  by_cases h : l ≤ 18
  · exact by_tail (by omega) (by omega)
  by_cases h' : l = 22
  · subst l
    exact ⟨twos,show Eligible 22 by decide,by simp [Family.numbers]; omega,by simp [Family.numbers]; omega⟩
  refine ⟨grid,trivial,?_⟩
  change w.1 < (gridSize _).1 ∧ w.2 < (gridSize _).2
  by_cases hl : l < 22
  · rw [show widthIndex l = 5 by unfold widthIndex; omega]
    norm_num [gridSize]
    omega
  let m := widthIndex l
  have hm : 6 ≤ m := by unfold m widthIndex; omega
  have hm' : l ≤ 4*m+2 := by unfold m widthIndex; omega
  change w.1 < m*(m+3)/2 ∧ w.2 < m^2+m-1
  have h₁ : 9*m ≤ m*(m+3) := by nlinarith
  have h₂ : 6*m ≤ m^2 := by nlinarith
  omega

theorem grid_strict {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (gridSize i).1 < (gridSize j).1 ∧ (gridSize i).2 < (gridSize j).2 := by
  have hv : i*(i+3)+2 ≤ j*(j+3) := by nlinarith
  have he : i^2+i < j^2+j := by nlinarith
  unfold gridSize
  dsimp only
  omega

theorem reduce_row (r : Row H) (hl : H.sum = l) :
    (∃ c : Family, c.Allowed l ∧ H = (c.form l).expand) ∨ Beaten l (size H) := by
  rw [size_of_row r]
  cases r with
  | f2 n s hn hs =>
    simp only [List.sum_append,List.sum_cons,List.sum_nil,sum_block] at hl
    exact .inr (linear (.inl (by simp [Row.numbers]; omega)) (by simp [Row.numbers]; omega))
  | f3 n hn =>
    have h : n ≤ (n+1).choose 2 := by
      rw [Nat.choose_two_right,Nat.add_sub_cancel]
      have : 2*n ≤ (n+1)*n := by nlinarith
      omega
    simp only [List.sum_cons,List.sum_nil] at hl
    exact .inr (linear (.inl (by simp [Row.numbers]; omega)) (by simp [Row.numbers]; omega))
  | f4zero t ht =>
    simp only [List.sum_append,List.sum_cons,List.sum_nil,sum_block] at hl
    exact .inr (linear (.inl (by simp [Row.numbers]; omega)) (by simp [Row.numbers]; omega))
  | f4one t ht =>
    simp only [List.sum_append,List.sum_cons,List.sum_nil,sum_block] at hl
    exact .inr (linear (.inr (by simp [Row.numbers]; omega)) (by simp [Row.numbers]; omega))
  | f4long t s ht hs =>
    simp only [List.sum_append,List.sum_cons,List.sum_nil,sum_block] at hl
    have hm : t+1 ≤ widthIndex l := by unfold widthIndex; omega
    rcases hm.eq_or_lt with hm|hm
    · refine .inl ⟨grid,trivial,?_⟩
      simp only [Family.form,Pattern.expand,← hm,show l-1-2*(t+1) = s by omega]
      rfl
    exact .inr ⟨grid,trivial,grid_strict (by omega : 1 ≤ t+1) hm⟩
  | f9tail s hs =>
    simp only [List.sum_append,List.sum_cons,List.sum_nil,sum_block] at hl
    refine .inl ⟨tail,trivial,?_⟩
    simp only [Family.form,Pattern.expand,show l-6 = s by omega]
    rfl
  | f10 m hm =>
    simp only [List.sum_append,List.sum_cons,List.sum_nil,sum_block] at hl
    by_cases h : m = 0
    · subst m
      exact .inr (by_tail (by simp [Row.numbers]) (by simp [Row.numbers]))
    refine .inl ⟨twos,show Eligible l by unfold Eligible; omega,?_⟩
    simp only [Family.form,Pattern.expand,show (l-4)/2 = m+2 by omega,
      show block 1 0 = [] from rfl,List.append_nil]
  | _ => exact .inr (by_tail (by simp [Row.numbers]) (by simp [Row.numbers]))

end FiniteHilbert.Length.Maxima
