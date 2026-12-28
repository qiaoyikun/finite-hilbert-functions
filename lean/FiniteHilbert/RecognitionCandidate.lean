import FiniteHilbert.RecognitionFull

/-!
# Constructing a proposed row

Each positive answer carries the data of a valid row. Its counts
and dimensions will be compared with the query in a final check.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

def build (a b : ℕ) : Tag → Option Answer
  | .single => single a b
  | .f2 => if h : 2 ≤ a ∧ 1 ≤ b then some (encode (.f2 a b h.1 h.2)) else none
  | .f3 => if h : 3 ≤ a then some (encode (.f3 a h)) else none
  | .f4zero => if h : 1 ≤ a then some (encode (.f4zero a h)) else none
  | .f4one => if h : 1 ≤ a then some (encode (.f4one a h)) else none
  | .f4long => if h : 1 ≤ a ∧ 2*a ≤ b then some (encode (.f4long a b h.1 h.2)) else none
  | .f5 => if h : 1 ≤ a then some (encode (.f5 a h)) else none
  | .f6 => if h : 2 ≤ a then some (encode (.f6 a h)) else none
  | .f7short => some (encode .f7short)
  | .f7long => if h : 4 ≤ a then some (encode (.f7long a h)) else none
  | .f8a => some (encode .f8a)
  | .f8b => some (encode .f8b)
  | .f8c => some (encode .f8c)
  | .f9zero => some (encode .f9zero)
  | .f9tail => if h : 1 ≤ a then some (encode (.f9tail a h)) else none
  | .f10 => if h : (a+2)%3 ≠ 1 then some (encode (.f10 a h)) else none
  | .f11a => some (encode .f11a)
  | .f11b => some (encode .f11b)
  | .f12 => if h : 2 ≤ a then some (encode (.f12 a h)) else none

theorem build_sound {a b : ℕ} {t : Tag} {z : Answer} (h : build a b t = some z) :
    ∃ H : HF, ∃ r : Row H, encode r = z := by
  cases t <;> simp only [build] at h
  case single => exact single_sound h
  all_goals try split at h
  all_goals first | contradiction | exact ⟨_,_,Option.some.inj h⟩

def args (d i k : ℕ) : Tag → ℕ × ℕ
  | .single => (d,k)
  | .f2 => (i,d-i)
  | .f3 => (i,0)
  | .f4zero => (k-2,0)
  | .f4one => (k-3,0)
  | .f4long => ((k-2)/2,d-k)
  | .f5 | .f9tail => (d-5,0)
  | .f6 | .f12 => (d-9,0)
  | .f7long => (d-7,0)
  | .f10 => (k-8,0)
  | _ => (0,0)

def candidate (q : Kind) (d i k : ℕ) : Option Answer :=
  let t := choose q d i k
  let p := args d i k t
  build p.1 p.2 t

theorem candidate_row (q : Kind) (r : Row H) :
    candidate q (width r) (index q r.numbers) (excess r) = some (encode r) := by
  simp only [candidate,choose_row]
  cases r <;> try rfl
  case f1 n e hn he => exact single_full n e hn he
  case f2 n s hn hs =>
    have hi : index q (n,n-1) = n := by cases q <;> simp [index]; omega
    simp only [width,tag,Row.numbers,hi,args,Nat.add_sub_cancel_left]
    rw [build,dif_pos ⟨hn,hs⟩]
  case f3 n hn =>
    have hi : index q (n,n-1) = n := by cases q <;> simp [index]; omega
    simp only [width,tag,Row.numbers,hi,args]
    rw [build,dif_pos hn]
  case f4long t s ht hs =>
    simp only [width,tag,excess,args,Nat.add_sub_cancel,show 2*t / 2 = t by omega,
      show 2+2*t+s-(2*t+2) = s by omega]
    rw [build,dif_pos ⟨ht,hs⟩]
  all_goals simp only [width,tag,excess,args,Nat.add_sub_cancel,Nat.add_sub_cancel_left]
  all_goals rw [build,dif_pos (by assumption)]

end FiniteHilbert.Recognition
