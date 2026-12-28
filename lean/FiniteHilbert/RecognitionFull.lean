import FiniteHilbert.RecognitionData

/-!
# Recovering the one-vertex row

For positive radical dimension d the quotient k/d is n-1.
Lookup of the degree uses the existing bounded Pascal search.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

open Inverse

def degree (l n : ℕ) :=
  (((fullPairs l).find? fun p ↦ p.1 == n).getD (0,0)).2

theorem degree_eq {n e l : ℕ} (hn : 1 ≤ n) (he : 1 ≤ e) (hl : pascal n e = l) :
    degree l n = e := by
  have h := (mem_fullPairs l n e).mpr ⟨hn,he,hl⟩
  unfold degree
  cases ha : (fullPairs l).find? (fun p ↦ p.1 == n) with
  | none => exact (List.find?_eq_none.mp ha (n,e) h (by simp)).elim
  | some p =>
    obtain ⟨m,f⟩ := p
    have hmn : m = n := by simpa using List.find?_some ha
    subst m
    have hp := (mem_fullPairs _ _ _).mp (List.mem_of_find?_eq_some ha)
    exact (pascal_right hn).injective (hp.2.2.trans hl.symm)

def fromPair (n e : ℕ) : Option Answer :=
  if h : 1 ≤ n ∧ 1 ≤ e then some (encode (.f1 n e h.1 h.2)) else none

def single (d k : ℕ) : Option Answer :=
  if d = 0 then some (encode .field) else
  fromPair (k/d+1) (degree (d+1) (k/d+1))

theorem single_full (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e) :
    single (pascal n e-1) ((n-1)*(pascal n e-1)) = some (encode (.f1 n e hn he)) := by
  have hl := pascal_mono n he
  rw [pascal_one] at hl
  have hd : 0 < pascal n e-1 := by omega
  rw [single,if_neg hd.ne',Nat.mul_div_cancel _ hd,show n-1+1 = n by omega,
    show pascal n e-1+1 = pascal n e by omega,degree_eq hn he rfl,fromPair,dif_pos ⟨hn,he⟩]

theorem single_sound {a : Answer} (h : single d k = some a) :
    ∃ H : HF, ∃ r : Row H, encode r = a := by
  unfold single at h
  split at h
  · exact ⟨_,.field,Option.some.inj h⟩
  unfold fromPair at h
  split at h
  · exact ⟨_,_,Option.some.inj h⟩
  contradiction

end FiniteHilbert.Recognition
