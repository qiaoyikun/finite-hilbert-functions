import FiniteHilbert.Length

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


/-- In these rows the length already determines the two counts. In
F1 there can be several distinct functions of the same length. -/
def column (l : ℕ) := ((8*l+9).sqrt-3)/2

def weight7 (l : ℕ) : ℕ × ℕ := if l = 10 then (13,22) else (14,24)
def weight8 (l : ℕ) : ℕ × ℕ :=
  if l = 9 then (3,2) else if l = 12 then (6,6) else (9,10)
def weight9 (l : ℕ) : ℕ × ℕ := if l = 6 then (8,9) else (18,31)
def weight11 (l : ℕ) : ℕ × ℕ := if l = 8 then (8,9) else (7,6)

theorem field : Weighted 0 0 {([1] : HF)} (fun l ↦ point 1 l • (1,0)) := by
  apply uniform (Counted.fixed (i := 0) [1] 1) (fun _ ↦ (1,0))
  rintro _ rfl
  exact size_of_row .field

theorem full : Weighted 1 1 F1 (fun l ↦ (ordered l + trivialCount l) • (1,0)) := by
  apply uniform cardF1 (fun _ ↦ (1,0))
  rintro _ ⟨⟨n,e⟩,⟨hn,he⟩,rfl⟩
  exact size_of_row (.f1 n e hn he)

theorem missing_column (n : ℕ) (hn : 3 ≤ n) :
    column [1,n,(n+1).choose 2 - 1].sum = n := by
  have he : [1,n,(n+1).choose 2 - 1].sum = missing n := by
    have hp : 6 ≤ (n+1).choose 2 :=
      Nat.choose_le_choose 2 (show 4 ≤ n+1 by omega)
    have he : (n+2).choose 2 = n+1+(n+1).choose 2 := by
      rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right]
    simp only [List.sum_cons,List.sum_nil,missing,pascal]
    omega
  rw [he,column,missing_square,Nat.sqrt_eq]
  omega

theorem single_relation : Weighted 3 3 F3
    (fun l ↦ squareCount l • (column l,column l-1)) := by
  apply uniform cardF3 (fun l ↦ (column l,column l-1))
  rintro _ ⟨n,hn,rfl⟩
  change 3 ≤ n at hn
  rw [missing_column n hn]
  exact size_of_row (.f3 n hn)

theorem cubic : Weighted 5 5 F5 (fun l ↦ ray 7 1 l • (3,2)) := by
  apply uniform cardF5 (fun _ ↦ (3,2))
  rintro _ ⟨s,hs,rfl⟩
  exact size_of_row (.f5 s hs)

theorem quartic : Weighted 6 6 F6 (fun l ↦ ray 12 1 l • (5,5)) := by
  apply uniform cardF6 (fun _ ↦ (5,5))
  rintro _ ⟨s,hs,rfl⟩
  exact size_of_row (.f6 s hs)

theorem seven : Weighted 7 7 F7 (fun l ↦ (point 10 l + ray 12 1 l) • weight7 l) := by
  apply uniform cardF7 weight7
  rintro _ ⟨s,hs,rfl⟩
  rcases hs with rfl|hs
  · exact size_of_row .f7short
  rw [tailOf,size_of_row (.f7long s hs),Row.numbers,weight7,if_neg]
  simp;omega

theorem eight : Weighted 8 8 F8
    (fun l ↦ (point 9 l + (point 12 l + point 15 l)) • weight8 l) := by
  apply uniform cardF8 weight8
  rintro _ ⟨u,⟨hl,hu⟩,rfl⟩
  rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl|rfl|rfl
  · exact size_of_row .f8a
  · exact size_of_row .f8b
  exact size_of_row .f8c

theorem nine : Weighted 9 9 F9 (fun l ↦ ray 6 1 l • weight9 l) := by
  apply uniform cardF9 weight9
  rintro _ ⟨s,_,rfl⟩
  cases s with
  | zero => exact size_of_row .f9zero
  | succ s =>
    rw [tailOf,size_of_row (.f9tail (s+1) (by omega)),Row.numbers,weight9,if_neg]
    simp;omega

theorem ten : Weighted 10 10 F10 (fun l ↦ num10 l • (3*l-8,6*l-23)) := by
  apply uniform cardF10 (fun l ↦ (3*l-8,6*l-23))
  rintro _ ⟨t,⟨ht,hm⟩,rfl⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [size_of_row (.f10 n hm),Row.numbers]
  simp only [List.sum_append,sum_block,List.sum_cons,List.sum_nil,Prod.mk.injEq]
  omega

theorem eleven : Weighted 11 12 F11 (fun l ↦ (point 8 l + point 16 l) • weight11 l) := by
  apply uniform cardF11 weight11
  rintro _ (rfl|rfl)
  · exact size_of_row .f11a
  exact size_of_row .f11b

theorem twelve : Weighted 13 13 F12 (fun l ↦ ray 12 1 l • (10,13)) := by
  apply uniform cardF12 (fun _ ↦ (10,13))
  rintro _ ⟨s,hs,rfl⟩
  exact size_of_row (.f12 s hs)

end FiniteHilbert.Length
