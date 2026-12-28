import FiniteHilbert.LongScalarTargetList
import FiniteHilbert.LongScalarIncoming

/-! Measured invariants of one vertex. A missing incoming count denotes the continuum. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {n r l d e i j : ℕ} {a b : ℕ → K}

open FiniteHilbert.BinaryForms
variable {hd : 2 ≤ d} {hl : d < e} {A B : Classes (hilbert d e)} {S T : Tag}


def Tag.level : Tag → ℕ
  | .zero => 0
  | .power 0 => 1
  | .power (_+1) => 2
  | .many _ => 3

def Tag.incoming (d : ℕ) : Tag → Option ℕ
  | .zero => some 1
  | .power 0 => some (d-2)
  | .power (j+1) =>
    if d-2 = 1 then some 0 else if d-2 = 2 then some 1
    else if d-2 = 3 ∧ j+1 = 2 then some 2 else none
  | .many _ => some 0

def Tag.dimension (d e : ℕ) (S : Tag) := e-d+1+S.level

open FiniteHilbert.Presentation FiniteHilbert.Moduli
open scoped ENat

theorem Describes.dimension (h : Describes hd hl S A) :
    fiberDimension A = S.dimension d e := by
  cases h with
  | zero => exact dim_zero hd hl
  | @power j hj =>
    cases j with
    | zero => exact dim_constant hd hl
    | succ => exact dim_mono hd hl (Nat.succ_pos _) hj
  | many hr hu => exact dim_many hd hl hr hu

theorem Describes.valency (h : Describes hd hl S A) :
    valencies A = ((S.incoming d).elim ⊤ (fun j ↦ (j : ℕ∞)), ↑S.targets.card) := by
  cases h with
  | zero => simp [valencies_zero hd hl,Tag.incoming,Tag.targets]
  | @power j hj =>
    cases j with
    | zero => simp [valencies_constant hd hl,Tag.incoming,Tag.targets]
    | succ j =>
      rw [valencies_mono hd hl (Nat.succ_pos _) hj]
      simp only [Tag.incoming,Tag.targets,Finset.card_singleton]
      split_ifs <;> simp
  | many hr hu =>
    rw [valencies_many hd hl hr hu,Tag.targets,
      Finset.card_image_of_injective _ (show Function.Injective Tag.power from fun _ _ h ↦
        Tag.power.inj h)]
    simp [Tag.incoming]


theorem Describes.continuum (h : Describes hd hl S A) (hs : S.incoming d = none) :
    Nonempty (Sources A ≃ ℂ) := by
  cases h with
  | zero => simp [Tag.incoming] at hs
  | many => simp [Tag.incoming] at hs
  | @power j hj =>
    cases j with
    | zero => simp [Tag.incoming] at hs
    | succ j =>
      apply continuum_sources hd hl (Nat.succ_pos _) hj
      rw [Tag.incoming] at hs
      unfold sourceBound
      split_ifs at hs
      omega

end FiniteHilbert.LongScalar
