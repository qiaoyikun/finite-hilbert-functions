import FiniteHilbert.IntegralTable
import FiniteHilbert.CubicDiagram
import FiniteHilbert.QuarticDiagram

/-! # F5 and F6 by one table for all scalar tails -/

open HilbertModality
namespace FiniteHilbert.ScalarTail
open IntegralTable

variable {e d m : ℕ}

def pureZ (p : ℕ) : Entry (Idx e d) :=
  if h : 0 < p ∧ p ≤ e then atom (.inl ⟨p-1,by omega⟩) else []

def wordZ (c : ℕ → ℤ) (p q : ℕ) : Entry (Idx e d) :=
  if hq : 0 < q then
    if h : p+q < d then atom (.inr (mixed p q hq h))
    else if p+q = d then scale (c q) (pureZ e) else []
  else pureZ p

def tableZ (e d : ℕ) (c : ℕ → ℤ) : IntegralTable :=
  number fun i j : Idx e d ↦ wordZ c (xp i + xp j) (yp i + yp j)

theorem eval_pureZ (B : Frame e d m) (p : ℕ) : eval B (pureZ p) = P B p := by
  unfold pureZ P
  split <;> simp

theorem eval_wordZ (B : Frame e d m) (c : ℕ → ℤ) (p q : ℕ) :
    eval B (wordZ c p q) = W B (fun i ↦ c i) p q := by
  unfold wordZ W
  split_ifs <;> simp [eval_pureZ]

theorem tableZ_correct {H : HF} (B : Frame e d (radicalDim H))
    (z : ℕ → ℤ) (c : Coeff) (hc : ∀ q, (z q : ℂ) = c q) (h : law B c ∈ X H) :
    (tableZ e d z).Represents (ofLaw (H := H) ⟨law B c,h⟩) := by
  apply number_represents _ _ B
  intro i j
  change law B c (B i) (B j) = _
  rw [law_basis, eval_wordZ, show (fun q ↦ (z q : ℂ)) = c from funext hc]

def cubicZ (a b c : ℤ) (q : ℕ) := if q = 1 then a else if q = 2 then b else c

def quarticZ (a b c : ℤ) (q : ℕ) := if q = 1 then 0 else cubicZ a b c (q-1)

namespace Three

def repZ : ℕ → Fin 3 → ℕ → ℤ
  | 0 => ![cubicZ 0 0 0, cubicZ 1 0 0, cubicZ 0 1 0]
  | _+1 => ![cubicZ 0 0 0, cubicZ 0 1 0, cubicZ 0 0 1]

theorem coeffs (s : ℕ) (i : Fin 3) (q) : (repZ s i q : ℂ) = rep s i q := by
  cases s <;> fin_cases i <;> simp [repZ, rep, cubicZ, cubic]

def tableZ (s : ℕ) (i : Fin 3) := ScalarTail.tableZ (s+3) 3 (repZ s i)

theorem tableZ_correct (s : ℕ) (i : Fin 3) : (tableZ s i).Represents (diagram s i) :=
  ScalarTail.tableZ_correct (family3 s).frame.some _ _ (coeffs s i) ((family3 s).mem _ _)

end Three

namespace Four

def repZ : Fin 5 → ℕ → ℤ := ![quarticZ 1 0 1, quarticZ 0 0 1, quarticZ 0 1 0,
  quarticZ 1 0 0, quarticZ 0 0 0]

theorem coeffs (i : Fin 5) (q) : (repZ i q : ℂ) = rep i q := by
  fin_cases i <;> simp [repZ, rep, quarticZ, quartic, cubicZ, cubic]

def tableZ (s : ℕ) (i : Fixed.f6.Vertex) := ScalarTail.tableZ (s+5) 4 (repZ i.idx)

theorem tableZ_correct (s : ℕ) (i : Fixed.f6.Vertex) :
    (tableZ s i).Represents (diagram s i) :=
  ScalarTail.tableZ_correct (family4 s).frame.some _ _ (coeffs i.idx) ((family4 s).mem _ _)

end Four

end FiniteHilbert.ScalarTail
