import FiniteHilbert.RecognitionCandidate

/-!
# Six ways to recognize a finite Hilbert function

Choose either count, then any two of the length, the smallest
law-orbit dimension and the largest automorphism dimension. Invalid
input is rejected by evaluating the proposed row a second time.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

inductive Labels where
  | lengthAut
  | lengthOrbit
  | dimensions
  deriving DecidableEq, Repr

abbrev Triple := ℕ × ℕ × ℕ

def observe (c l o r : ℕ) : Labels → Triple
  | .lengthAut => (l,c,r)
  | .lengthOrbit => (l,c,o)
  | .dimensions => (c,o,r)

def Answer.read (a : Answer) (q : Kind) (z : Labels) :=
  observe (q.get a.counts) (a.d+1) (a.d^2-(a.d+a.k)) (a.d+a.k) z

def offset : Kind → ℕ
  | .classes => 0
  | .covers => 1

def normalize (q : Kind) (z : Labels) (x : Triple) : Triple :=
  match z with
  | .lengthAut => (x.1-1,x.2.1+offset q,x.2.2-(x.1-1))
  | .lengthOrbit =>
    let w := x.1-1
    (w,x.2.1+offset q,w^2-x.2.2-w)
  | .dimensions =>
    let w := Nat.sqrt (x.2.1+x.2.2)
    (w,x.1+offset q,x.2.2-w)

theorem normalize_read (a : Answer) (q : Kind) (z : Labels) (ha : a.d+a.k ≤ a.d^2) :
    normalize q z (a.read q z) = (a.d,index q a.counts,a.k) := by
  have hi : q.get a.counts + offset q = index q a.counts := by cases q <;> rfl
  cases z <;> simp only [normalize,Answer.read,observe,hi,Nat.add_sub_cancel,
    Nat.add_sub_cancel_left,Nat.sub_add_cancel ha,Nat.sqrt_eq',Prod.mk.injEq,true_and]
  omega

theorem encode_bound (r : Row H) : (encode r).d + (encode r).k ≤ (encode r).d^2 := by
  have h := closed_orbit r
  rw [closed_derivations] at h
  simp only [encode_eq]
  omega

def propose (q : Kind) (z : Labels) (x : Triple) : Option Answer :=
  let a := normalize q z x
  candidate q a.1 a.2.1 a.2.2

def recover (q : Kind) (z : Labels) (x : Triple) : Option Answer :=
  (propose q z x).filter fun a ↦ decide (a.read q z = x)

theorem recover_row (q : Kind) (z : Labels) (r : Row H) :
    recover q z ((encode r).read q z) = some (encode r) := by
  have h : propose q z ((encode r).read q z) = some (encode r) := by
    simp only [propose,normalize_read _ q z (encode_bound r)]
    simp only [encode_eq]
    exact (candidate_row q r).trans (congrArg some (encode_eq r))
  simp [recover,h]

theorem recover_sound {z : Labels} {x : Triple} {a : Answer}
    (h : recover q z x = some a) :
    a.read q z = x ∧ ∃ H : HF, ∃ r : Row H, encode r = a := by
  obtain ⟨hp,he⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨of_decide_eq_true he,build_sound hp⟩

end FiniteHilbert.Recognition
