import FiniteHilbert.PencilGram

/-! Polynomial families on the upper triangular matrix chart. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

open ScalarCurve

theorem curve_neg {a : ℂ → ℂ} (h : ScalarCurve a) : ScalarCurve (fun t ↦ -a t) := by
  simpa using (const (-1)).mul h

theorem curve_sub {a b : ℂ → ℂ} (h : ScalarCurve a) (k : ScalarCurve b) :
    ScalarCurve (fun t ↦ a t - b t) := by
  simp only [sub_eq_add_neg]
  exact h.add (curve_neg k)

structure Gram.Moves (A : ℂ → Gram ℂ) : Prop where
  a00 : ScalarCurve fun t ↦ (A t).a00
  a01 : ScalarCurve fun t ↦ (A t).a01
  a02 : ScalarCurve fun t ↦ (A t).a02
  a03 : ScalarCurve fun t ↦ (A t).a03
  a11 : ScalarCurve fun t ↦ (A t).a11
  a12 : ScalarCurve fun t ↦ (A t).a12
  a13 : ScalarCurve fun t ↦ (A t).a13
  a22 : ScalarCurve fun t ↦ (A t).a22
  a23 : ScalarCurve fun t ↦ (A t).a23
  a33 : ScalarCurve fun t ↦ (A t).a33

variable {A B : ℂ → Gram ℂ}

theorem Gram.stationary (A : Gram ℂ) : Moves fun _ ↦ A := by
  constructor <;> apply ScalarCurve.const

theorem Gram.Moves.curve (h : Moves A) (x y : Vec 4) :
    ScalarCurve fun t ↦ (A t).form x y := by
  obtain ⟨a00,a01,a02,a03,a11,a12,a13,a22,a23,a33⟩ := h
  unfold form
  repeat' first | assumption | apply ScalarCurve.const | apply ScalarCurve.add |
    apply ScalarCurve.mul

theorem pencil_arc (ha : Gram.Moves A) (hb : Gram.Moves B) :
    Arc (fun t ↦ pencil (A t) (B t)) := by
  intro x y i
  simp only [tensor_pencil]
  fin_cases i
  exacts [ha.curve x y,hb.curve x y]

end FiniteHilbert.Segre.Four
