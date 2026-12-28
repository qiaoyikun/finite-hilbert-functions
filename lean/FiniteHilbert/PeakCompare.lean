import FiniteHilbert.PeakForms

/-! Sharp cutoffs for the three competing families. -/

namespace FiniteHilbert.Length.Maxima
open Family

def Kind.early : Kind → ℕ
  | .classes => 18
  | .covers => 22

def Kind.late : Kind → ℕ
  | .classes => 82
  | .covers => 88

def Kind.pick (k : Kind) (l : ℕ) : Family :=
  if Eligible l ∧ l ≤ k.late then twos else if l ≤ k.early then tail else grid

abbrev Tie (k : Kind) (l : ℕ) := k = .covers ∧ l = 88

def Kind.atLength (k : Kind) (l : ℕ) (c : Family) := k.get (c.numbers l)

def Kind.best (k : Kind) (l : ℕ) := k.atLength l (k.pick l)

variable (k : Kind) {l : ℕ}

theorem pick_allowed (l : ℕ) : (k.pick l).Allowed l := by
  rw [Kind.pick]
  split
  · exact (by assumption : Eligible l ∧ l ≤ k.late).1
  split <;> trivial

theorem tail_grid (l : ℕ) :
    if l ≤ k.early then k.atLength l grid < k.atLength l tail
    else k.atLength l tail < k.atLength l grid := by
  let m := widthIndex l
  have h : 4*m ≤ l+1 ∧ l ≤ 4*m+2 := by unfold m widthIndex; omega
  cases k with
  | classes =>
    change if l ≤ 18 then m*(m+3)/2 < 18 else 18 < m*(m+3)/2
    split
    · have : m ≤ 4 := by omega
      have : m*(m+3) ≤ 28 := by nlinarith
      omega
    have : 5 ≤ m := by omega
    have : 40 ≤ m*(m+3) := by nlinarith
    omega
  | covers =>
    change if l ≤ 22 then m^2+m-1 < 31 else 31 < m^2+m-1
    split
    · have : m ≤ 5 := by omega
      have : m^2 ≤ 25 := by nlinarith
      omega
    have : 6 ≤ m := by omega
    have : 36 ≤ m^2 := by nlinarith
    omega

theorem tail_twos (hl : Eligible l) : k.atLength l tail < k.atLength l twos := by
  unfold Eligible at hl
  cases k <;> simp [Kind.atLength,Family.numbers,Kind.get] <;> omega

/-- At an eligible length, writing m for the grid index gives 4m ≤ l ≤ 4m+2.
The vertices cross between m=20 and m=21. For the edges m=22 is the tie. -/
theorem grid_twos (hl : Eligible l) :
    if l ≤ k.late then
      if Tie k l then k.atLength l grid = k.atLength l twos
      else k.atLength l grid < k.atLength l twos
    else k.atLength l twos < k.atLength l grid := by
  unfold Eligible at hl
  let m := widthIndex l
  have h : 4*m ≤ l ∧ l ≤ 4*m+2 := by unfold m widthIndex; omega
  have hm : 2 ≤ m := by omega
  cases k with
  | classes =>
    rw [if_neg (show ¬Tie .classes l from fun h ↦ by cases h.1)]
    change if l ≤ 82 then m*(m+3)/2 < 3*l-8 else 3*l-8 < m*(m+3)/2
    split
    · have hu : m ≤ 20 := by omega
      have : m*(m+3)+20 ≤ 24*m := by nlinarith
      omega
    have hu : 21 ≤ m := by omega
    have : 24*m ≤ m*(m+3) := by nlinarith
    omega
  | covers =>
    change if l ≤ 88 then
      if Tie .covers l then m^2+m-1 = 6*l-23 else m^2+m-1 < 6*l-23
      else 6*l-23 < m^2+m-1
    split
    · split
      · have : l = 88 := (by assumption : Tie .covers l).2
        have he : m = 22 := by omega
        rw [he,this]
        decide
      have : l ≠ 88 := fun e ↦ (by assumption : ¬Tie .covers l) ⟨rfl,e⟩
      have hu : m ≤ 21 := by omega
      have : m^2+22 < 23*m := by nlinarith
      omega
    have hu : 23 ≤ m := by omega
    have : 23*m ≤ m^2 := by nlinarith
    omega

theorem twos_of_tie (ht : Tie k l) : Eligible l ∧ l ≤ k.late := by
  rcases ht with ⟨rfl,rfl⟩
  decide

theorem late_after_early (k : Kind) : k.early ≤ k.late := by cases k <;> decide

theorem comparison (c : Family) (hc : c.Allowed l) :
    k.atLength l c ≤ k.best l ∧
    (k.atLength l c = k.best l ↔ c = k.pick l ∨ Tie k l ∧ c = grid) := by
  rw [Kind.best,Kind.pick]
  split
  · rename_i ht
    have ha := tail_twos k ht.1
    have hb := grid_twos k ht.1
    rw [if_pos ht.2] at hb
    cases c with
    | tail => simp [ha.le,ha.ne]
    | twos => simp
    | grid =>
      by_cases he : Tie k l
      · rw [if_pos he] at hb
        exact ⟨hb.le,fun _ ↦ Or.inr ⟨he,rfl⟩,fun _ ↦ hb⟩
      rw [if_neg he] at hb
      simp [he,hb.le,hb.ne]
  rename_i hn
  have ht : ¬Tie k l := fun h ↦ hn (twos_of_tie k h)
  have ha := tail_grid k l
  have htw (he : Eligible l) :
      k.atLength l twos < k.atLength l grid ∧ k.early < l := by
    have hg := grid_twos k he
    have h : ¬l ≤ k.late := fun h ↦ hn ⟨he,h⟩
    rw [if_neg h] at hg
    exact ⟨hg,(late_after_early k).trans_lt (lt_of_not_ge h)⟩
  split
  · rename_i hl
    rw [if_pos hl] at ha
    cases c with
    | tail => simp
    | twos => exact (hl.not_gt (htw hc).2).elim
    | grid => simp [ht,ha.le,ha.ne]
  rename_i hl
  rw [if_neg hl] at ha
  cases c with
  | tail => simp [ha.le,ha.ne]
  | twos =>
    have h := (htw hc).1
    simp [h.le,h.ne]
  | grid => simp

end FiniteHilbert.Length.Maxima
