import FiniteHilbert.SummaryCorrect
import HilbertModality.CountFinite

/-!
# The least presentation dimension and largest automorphism dimension

Subtract the radical dimension from the dimension of the stabilizer
at the unique closed class. In particular this cancels the free length
of every variable tail except in the one-vertex case.
-/

open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Recognition

variable {H : HF}

def least : Row H → ℕ
  | .field | .f1 .. => 0
  | .f2 n s .. => (n-1)*s
  | .f3 n _ => n-1
  | .f4zero t _ | .f4one t _ => t
  | .f4long _ s .. | .f5 s _ | .f6 s _ | .f7long s _ => s
  | .f7short | .f8b => 2
  | .f8a => 1
  | .f8c | .f9zero | .f11a => 3
  | .f9tail s _ => 2*(s+1)
  | .f10 m _ => 3*(m+2)
  | .f11b => 5
  | .f12 s _ => 2*s

theorem last_coords (j m : ℕ) :
    Binary.coords j m (Binary.rows j m).bot = (j+m,j+m+1) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    change Binary.coords (j+1) m (Binary.rows (j+1) m).bot = _
    rw [ih,show j+1+m = j+(m+1) by omega]

theorem least_eq (r : Row H) : r.dimension r.smallest = least r := by
  cases r <;> try rfl
  case f2 n s hn hs =>
    change (n-1)*s + Row.pairCount n - Row.pairCount (n-0) = _
    rw [Nat.sub_zero,Nat.add_sub_cancel]
    rfl
  case f3 n hn =>
    change Row.pairCount (n+1) - 1 - Row.pairCount (n-0) = n-1
    rw [Nat.sub_zero,Row.pairCount_eq,Row.pairCount_eq,Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    change n + n.choose 2 - 1 - n.choose 2 = n-1
    omega
  case f4zero t ht =>
    change 2*(t+1) - ((0 : Fin (t+1)).rev.val + 2) = t
    simp [Fin.rev]
    omega
  case f4one t ht =>
    simp only [Row.dimension,Row.smallest,Binary.ladder,last_coords,least]
    split <;> omega
  case f4long t s ht hs =>
    simp only [Row.dimension,Row.smallest,Binary.triangle,last_coords,least]
    omega
  case f10 m hm =>
    simp only [Row.dimension,Row.smallest,Ternary.layerLevel_zero,least,Nat.add_zero]

/-- Radical dimension, computed without expanding any blocks. -/
def width : Row H → ℕ
  | .field => 0
  | .f1 n e .. => pascal n e - 1
  | .f2 n s .. => n+s
  | .f3 n _ => n + ((n+1).choose 2 - 1)
  | .f4zero t _ => 2+2*t
  | .f4one t _ => 3+2*t
  | .f4long t s .. => 2+2*t+s
  | .f5 s _ | .f9tail s _ => 5+s
  | .f6 s _ | .f12 s _ => 9+s
  | .f7short => 9
  | .f7long s _ => 7+s
  | .f8a => 8
  | .f8b => 11
  | .f8c => 14
  | .f9zero => 5
  | .f10 m _ => 7+2*m
  | .f11a => 7
  | .f11b => 15

theorem length_eq (r : Row H) : H.sum = width r + 1 := by
  cases r
  case f1 n e hn he =>
    have h : 1 ≤ pascal n e := by rw [← full_length]; simp [fullSequence]
    rw [width,full_length]
    omega
  all_goals simp only [width,List.sum_append,List.sum_cons,List.sum_nil,sum_block]; omega

theorem radical_eq (r : Row H) : radicalDim H = width r := by
  have he : H.sum = radicalDim H + 1 := by
    cases r <;> exact (Nat.add_comm 1 _)
  exact Nat.add_right_cancel (he.symm.trans (length_eq r))

/-- Largest automorphism dimension minus the radical dimension. -/
def excess : Row H → ℕ
  | .field => 0
  | .f1 n e .. => (n-1)*(pascal n e-1)
  | .f2 n _ .. => n*(n-1)
  | .f3 n _ => (n-1)*(n + ((n+1).choose 2 - 1) - 1)
  | .f4zero t _ => t+2
  | .f4one t _ => t+3
  | .f4long t _ .. => 2*t+2
  | .f5 .. => 5
  | .f6 .. | .f8b => 9
  | .f7short | .f7long .. | .f8a | .f9zero => 7
  | .f8c | .f11a => 11
  | .f9tail .. => 8
  | .f10 m _ => m+8
  | .f11b => 25
  | .f12 .. => 18

theorem excess_sum (r : Row H) :
    least r + (width r + excess r) = embDim H * width r := by
  cases r
  case field => rfl
  case f1 n e hn he =>
    have hh : embDim (fullSequence n e) = n := by
      cases e
      · omega
      rw [full_start]
      rfl
    rw [hh,least,width,excess,Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right (pascal n e-1) hn
    simp only [one_mul] at this
    omega
  case f2 n s hn hs =>
    change (n-1)*s + (n+s+n*(n-1)) = n*(n+s)
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one,Nat.mul_add]
    have he := Nat.mul_le_mul_right n (show 1 ≤ n by omega)
    have hs' := Nat.mul_le_mul_right s (show 1 ≤ n by omega)
    simp only [one_mul] at he hs'
    omega
  case f3 n hn =>
    let d := n + ((n+1).choose 2 - 1)
    change n-1 + (d + (n-1)*(d-1)) = n*d
    have hd : 1 ≤ d := by unfold d; omega
    rw [Nat.mul_sub,mul_one,← add_assoc,add_comm (n-1) d,add_assoc,
      Nat.add_sub_of_le (by simpa using Nat.mul_le_mul_left (n-1) hd)]
    simpa only [one_mul,show 1+(n-1) = n by omega] using (add_mul 1 (n-1) d).symm
  all_goals simp only [least,width,excess,embDim,coeff,List.cons_append,List.getD_cons_succ,
    List.getD_cons_zero] <;> omega

theorem closed_derivations (r : Row H) :
    derivations r.smallestClass = width r + excess r := by
  have he : Presentation.fiberDimension r.smallestClass + derivations r.smallestClass =
      embDim H * radicalDim H :=
    (class_dimensions _ _ (lawOrbit_refl _)).2
  rw [Row.smallestClass,r.dimension_eq,least_eq,radical_eq r,← excess_sum r] at he
  exact Nat.add_left_cancel he

theorem closed_orbit (r : Row H) :
    orbitDimension r.smallestClass + derivations r.smallestClass = width r ^ 2 := by
  rw [← radical_eq r]
  exact (class_dimensions _ _ (lawOrbit_refl _)).1

end FiniteHilbert.Recognition
