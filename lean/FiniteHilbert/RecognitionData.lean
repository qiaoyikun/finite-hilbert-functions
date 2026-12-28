import FiniteHilbert.RecognitionFamilies
import FiniteHilbert.OrderSolutions

/-!
# Compressed answers for the labelled inverse problem

No coefficient list or Hasse diagram needs to be constructed.
The only binomial computations use the smaller index or the
degree-two polynomial formula.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

open Inverse

def coefficients : Row H → Solution
  | .field => .runs ⟨[1],0,0⟩
  | .f1 n e .. => .full n e
  | .f2 n s .. => .runs ⟨[1,n],0,s⟩
  | .f3 n _ => .runs ⟨[1,n,Row.pairCount (n+1)-1],0,0⟩
  | .f4zero t _ => .runs ⟨[1,2],t,0⟩
  | .f4one t _ => .runs ⟨[1,2],t,1⟩
  | .f4long t s .. => .runs ⟨[1,2],t,s⟩
  | .f5 s _ => .runs ⟨[1,2,3],0,s⟩
  | .f6 s _ => .runs ⟨[1,2,3,4],0,s⟩
  | .f7short => .runs ⟨[1,2,3,2],0,2⟩
  | .f7long s _ => .runs ⟨[1,2,3,2],0,s⟩
  | .f8a => .runs ⟨[1,2,3,3],0,0⟩
  | .f8b => .runs ⟨[1,2,3,3,3],0,0⟩
  | .f8c => .runs ⟨[1,2,3,3,3,3],0,0⟩
  | .f9zero => .runs ⟨[1,3,2],0,0⟩
  | .f9tail s _ => .runs ⟨[1,3,2],0,s⟩
  | .f10 m _ => .runs ⟨[1,3],m+2,0⟩
  | .f11a => .runs ⟨[1,3,4],0,0⟩
  | .f11b => .runs ⟨[1,3,5,7],0,0⟩
  | .f12 s _ => .runs ⟨[1,3,6],0,s⟩

theorem expand_eq (r : Row H) : (coefficients r).expand = H := by
  cases r <;> try rfl
  case f3 n hn => simp [coefficients,Solution.expand,Pattern.expand,Row.pairCount_eq,block]
  all_goals simp [coefficients,Solution.expand,Pattern.expand,block]

def binomial (n e : ℕ) :=
  if n ≤ e then Pascal.value e n else Pascal.value n e

theorem binomial_eq (n e : ℕ) : binomial n e = pascal n e := by
  unfold binomial
  split <;> rw [Pascal.value_eq]
  exact pascal_symm _ _

/-- Specialize the two cases that involve binomial coefficients. -/
def parameters (r : Row H) : ℕ × ℕ :=
  match r with
  | .f1 n e .. => (binomial n e-1,(n-1)*(binomial n e-1))
  | .f3 n _ =>
    let d := n + (Row.pairCount (n+1)-1)
    (d,(n-1)*(d-1))
  | _ => (width r,excess r)

theorem parameters_eq (r : Row H) : parameters r = (width r,excess r) := by
  cases r <;> try rfl
  all_goals simp only [parameters,excess,width,binomial_eq,Row.pairCount_eq]

structure Answer where
  solution : Solution
  counts : ℕ × ℕ
  d : ℕ
  k : ℕ
  deriving DecidableEq, Repr

def encode (r : Row H) : Answer :=
  ⟨coefficients r,r.numbers,(parameters r).1,(parameters r).2⟩

theorem encode_eq (r : Row H) : encode r =
    ⟨coefficients r,r.numbers,width r,excess r⟩ := by
  simp only [encode,parameters_eq]

end FiniteHilbert.Recognition
