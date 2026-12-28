import FiniteHilbert.IntegralTable
import FiniteHilbert.Spine

/-! # Pure powers shared by the tables with a terminal string -/

open HilbertModality
namespace FiniteHilbert.Spine
open IntegralTable

variable {e d : ℕ} {I : Type}

def pureZ (p : ℕ) : Entry (Idx e I) :=
  if h : 0 < p ∧ p ≤ e then atom (.inl ⟨p-1,by omega⟩) else []

@[simp] theorem eval_pureZ (B : Frame e I d) (p : ℕ) : eval B (pureZ p) = P B p := by
  unfold pureZ P
  split <;> simp

end FiniteHilbert.Spine
