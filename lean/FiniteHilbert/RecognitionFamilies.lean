import FiniteHilbert.RecognitionTest

/-!
# Separation of the binary and ternary families

The excess k alone recovers the moving index in each family.
The signs of d+3-2k and d+9-2k eliminate the two short lengths.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

private theorem skip {P : Prop} [Decidable P] {t : Tag} {a : Option Tag} :
    (if P then some t else a) = none ↔ ¬P ∧ a = none := by
  split <;> simp_all

private theorem quadratic (hi : 3 ≤ i) (hk : k ≤ i+1) : k < i*(i-1) := by
  have := Nat.mul_le_mul_left i (show 2 ≤ i-1 by omega)
  omega

theorem zero_test (q : Kind) (t : ℕ) (ht : 1 ≤ t) :
    choose q (2+2*t) (t+1) (t+2) = .f4zero := by
  rw [choose_small (by omega) (by
    by_cases h : t = 1
    · subst t; decide
    exact .inl (quadratic (by omega) (by omega)))]
  have hh : table q (2+2*t) (t+1) (t+2) = none := by
    cases q <;> simp only [table,index,skip,and_true] <;> omega
  simp only [other,hh,Option.getD_none]
  split_ifs <;> first | rfl | omega

theorem one_test (q : Kind) (t : ℕ) (ht : 1 ≤ t) :
    choose q (3+2*t) (index q (2*(t+1)+1,3*(t+1)-1)) (t+3) = .f4one := by
  have hi : t+3 ≤ index q (2*(t+1)+1,3*(t+1)-1) := by
    cases q <;> simp only [index] <;> omega
  rw [choose_small (by omega) (.inl (quadratic (by omega) (by omega)))]
  have hh : table q (3+2*t) (index q (2*(t+1)+1,3*(t+1)-1)) (t+3) = none := by
    cases q <;> simp only [table,index,skip,and_true] <;> omega
  simp only [other,hh,Option.getD_none]
  split_ifs <;> first | rfl | omega

theorem layers_test (q : Kind) (m : ℕ) :
    choose q (7+2*m) (index q (6*(m+3)-2,12*(m+3)-11)) (m+8) = .f10 := by
  have hi : m+8 ≤ index q (6*(m+3)-2,12*(m+3)-11) := by
    cases q <;> simp only [index] <;> omega
  rw [choose_small (by omega) (.inl (quadratic (by omega) (by omega)))]
  have hh : table q (7+2*m) (index q (6*(m+3)-2,12*(m+3)-11)) (m+8) = none := by
    cases q <;> simp only [table,index,skip,and_true] <;> omega
  simp only [other,hh,Option.getD_none]
  split_ifs <;> first | rfl | omega

theorem triangle_large (q : Kind) (t : ℕ) (ht : 1 ≤ t) :
    2*t+2 < index q ((t+1)*(t+4)/2,(t+1)^2+(t+1)-1) := by
  cases q
  · have := Nat.mul_le_mul_left (t+1) (show 5 ≤ t+4 by omega)
    simp only [index]
    omega
  simp only [index,pow_two]
  have := Nat.mul_le_mul_left (t+1) (show 2 ≤ t+1 by omega)
  omega

theorem long_test (q : Kind) (t s : ℕ) (ht : 1 ≤ t) (hs : 2*t ≤ s) :
    choose q (2+2*t+s) (index q ((t+1)*(t+4)/2,(t+1)^2+(t+1)-1)) (2*t+2) =
      .f4long := by
  have hi := triangle_large q t ht
  rw [choose_small (by omega) (.inl (quadratic (by omega) (by omega)))]
  have hh : table q (2+2*t+s) (index q ((t+1)*(t+4)/2,(t+1)^2+(t+1)-1)) (2*t+2) =
      none := by
    by_cases he : t = 3
    · subst t
      cases q <;> rfl
    cases q <;> simp only [table,index,skip,and_true] at * <;> omega
  simp only [other,hh,Option.getD_none]
  split_ifs <;> first | rfl | omega

/-- The three input numbers determine the family, even with covers
in place of classes. -/
theorem choose_row (q : Kind) (r : Row H) :
    choose q (width r) (index q r.numbers) (excess r) = tag r := by
  cases r
  case f2 n s hn hs =>
    have hi : index q (n,n-1) = n := by cases q <;> simp [index]; omega
    simp only [width,Row.numbers,hi,excess,tag,choose_stretch q _ _ hn]
  case f3 n hn =>
    have hi : index q (n,n-1) = n := by cases q <;> simp [index]; omega
    simp only [width,Row.numbers,hi,excess,tag]
    have he : 4 ≤ (n+1).choose 2 :=
      (show 4 ≤ Nat.choose 4 2 by decide).trans (Nat.choose_le_choose _ (by omega))
    exact choose_quadric q n hn (by omega)
  case f4zero t ht =>
    have hi : index q (t+1,t) = t+1 := by cases q <;> rfl
    simp only [width,Row.numbers,hi,excess,tag,zero_test q t ht]
  case f4one t ht => exact one_test q t ht
  case f4long t s ht hs => exact long_test q t s ht hs
  case f10 m hm => exact layers_test q m
  all_goals cases q <;> rfl

end FiniteHilbert.Recognition
