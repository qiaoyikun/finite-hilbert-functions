import FiniteHilbert.ClosedLabels
import FiniteHilbert.PeakForms

/-!
# Reading the row from one count and one dimension

Both counts are normalized to start at one. On a chain they then
coincide. Rows with a constant count have a separate small table.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

/-- Count vertices, or count covers and add one. -/
def index : Kind → ℕ × ℕ → ℕ
  | .classes => Prod.fst
  | .covers => fun p ↦ p.2 + 1

inductive Tag where
  | single
  | f2
  | f3
  | f4zero
  | f4one
  | f4long
  | f5
  | f6
  | f7short
  | f7long
  | f8a
  | f8b
  | f8c
  | f9zero
  | f9tail
  | f10
  | f11a
  | f11b
  | f12
  deriving DecidableEq, Repr

def tag : Row H → Tag
  | .field | .f1 .. => .single
  | .f2 .. => .f2
  | .f3 .. => .f3
  | .f4zero .. => .f4zero
  | .f4one .. => .f4one
  | .f4long .. => .f4long
  | .f5 .. => .f5
  | .f6 .. => .f6
  | .f7short => .f7short
  | .f7long .. => .f7long
  | .f8a => .f8a
  | .f8b => .f8b
  | .f8c => .f8c
  | .f9zero => .f9zero
  | .f9tail .. => .f9tail
  | .f10 .. => .f10
  | .f11a => .f11a
  | .f11b => .f11b
  | .f12 .. => .f12

/-- All constant pairs outside the chains F2 and F3, F4 and F10.
Only the F11a cover pair needs a length check here. -/
def table (q : Kind) (d i k : ℕ) : Option Tag :=
  if k = 5 ∧ i = index q (3,2) then some .f5 else
  if k = 9 ∧ i = index q (5,5) then some .f6 else
  if k = 7 ∧ i = index q (13,22) then some .f7short else
  if k = 7 ∧ i = index q (14,24) then some .f7long else
  if k = 7 ∧ i = index q (3,2) then some .f8a else
  if k = 9 ∧ i = index q (6,6) then some .f8b else
  if k = 11 ∧ i = index q (9,10) then some .f8c else
  if k = 7 ∧ i = index q (8,9) then some .f9zero else
  if k = 8 ∧ i = index q (18,31) then some .f9tail else
  if k = 11 ∧ i = index q (8,9) ∧ d = 7 then some .f11a else
  if k = 25 ∧ i = index q (7,6) then some .f11b else
  if k = 18 ∧ i = index q (10,13) then some .f12 else
  none

def other (q : Kind) (d i k : ℕ) :=
  (table q d i k).getD
    (if d+9 = 2*k then .f10 else if d+3 = 2*k then .f4one else
      if i+1 = k then .f4zero else .f4long)

def choose (q : Kind) (d i k : ℕ) : Tag :=
  if i = 1 then .single else
  if k = i*(i-1) then .f2 else
  if i*(i-1)+2 ≤ k then .f3 else
  other q d i k

theorem choose_small (hi : 2 ≤ i) (hk : k < i*(i-1) ∨ k = i*(i-1)+1) :
    choose q d i k = other q d i k := by
  unfold choose
  split_ifs <;> first | rfl | omega

theorem choose_single (q : Kind) (d k : ℕ) : choose q d 1 k = .single := rfl

theorem choose_stretch (q : Kind) (d n : ℕ) (hn : 2 ≤ n) :
    choose q d n (n*(n-1)) = .f2 := by
  simp [choose,show n ≠ 1 by omega]

theorem choose_quadric (q : Kind) (n : ℕ) (hn : 3 ≤ n)
    (hd : n+3 ≤ d) : choose q d n ((n-1)*(d-1)) = .f3 := by
  have he : n*(n-1)+2 ≤ (n-1)*(d-1) := by
    rw [Nat.mul_comm n]
    calc
      _ ≤ (n-1)*(n+2) := by rw [Nat.mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  unfold choose
  split_ifs <;> first | rfl | omega

end FiniteHilbert.Recognition
