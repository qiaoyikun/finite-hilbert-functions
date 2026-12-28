import FiniteHilbert.MomentTest

/-! Either of the two binary families, from two arbitrary coefficient lists. -/
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal FiniteHilbert.Presentation FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d j k : ℕ} {H : HF}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}

variable [DecidableEq K] {b c : ℕ → K}

/-- Defined exactly on pairs of nonzero forms. -/
def sameForm? (d : ℕ) (b c : ℕ → K) : Option Bool :=
  match prepare d b, prepare d c with
  | some S, some T => some (S.same T)
  | _, _ => none

theorem sameForm_none (hd : 2 ≤ d) (φ : K →+* ℂ) :
    sameForm? d b c = none ↔ (∀ j ≤ d, b j = 0) ∨ (∀ j ≤ d, c j = 0) := by
  rw [← prepare_none hd φ,← prepare_none hd φ]
  unfold sameForm?
  cases prepare d b <;> cases prepare d c <;> simp

theorem sameForm_correct (hd : 2 ≤ d) (φ : K →+* ℂ)
    (hb : full (suffix d) (φ ∘ b) ≠ 0) (hc : full (suffix d) (φ ∘ c) ≠ 0) :
    let A := atForm hd _ hb
    let B := atForm hd _ hc
    (sameForm? d b c = some true ↔ A = B) ∧
    (sameForm? d b c = some true ↔ (duality hd).dual A = (duality hd).dual B) := by
  obtain ⟨S,hs⟩ := prepared hd φ hb
  obtain ⟨T,ht⟩ := prepared hd φ hc
  obtain ⟨_,u,hu,h₁,h₂⟩ := prepare_correct hd φ hs
  obtain ⟨_,v,hv,g₁,g₂⟩ := prepare_correct hd φ ht
  dsimp only
  rw [h₂,g₂,h₁,g₁,sameForm?,hs,ht]
  simp only [Option.some.injEq]
  exact ⟨hu.same hv _ (by omega),hu.same hv _ (by omega)⟩

end FiniteHilbert.Moments
