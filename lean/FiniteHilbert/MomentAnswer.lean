import FiniteHilbert.MomentOrder
import FiniteHilbert.MomentForm

/-! End-to-end comparison on the original algebra classes. -/
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal FiniteHilbert.Presentation FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d j k : ℕ} {H : HF}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}

variable [DecidableEq K] {b c : ℕ → K}

def answer? (d : ℕ) (b c : ℕ → K) : Option OrderAnswer :=
  match prepare d b, prepare d c with
  | some S, some T => some (S.answer T)
  | _, _ => none

theorem answer_none (hd : 2 ≤ d) (φ : K →+* ℂ) :
    answer? d b c = none ↔ (∀ j ≤ d, b j = 0) ∨ (∀ j ≤ d, c j = 0) := by
  rw [← prepare_none hd φ,← prepare_none hd φ]
  unfold answer?
  cases prepare d b <;> cases prepare d c <;> simp

theorem answer_correct (hd : 2 ≤ d) (φ : K →+* ℂ) (b c : ℕ → K) {z : OrderAnswer}
    (h : answer? d b c = some z) :
    ∃ (hb : full (suffix d) (φ ∘ b) ≠ 0) (hc : full (suffix d) (φ ∘ c) ≠ 0),
      let A := atForm hd _ hb
      let B := atForm hd _ hc
      z.Correct A B ∧ z.Correct ((duality hd).dual A) ((duality hd).dual B) := by
  unfold answer? at h
  split at h
  · rename_i S T hs ht
    cases h
    obtain ⟨hb,u,hu,h₁,_⟩ := prepare_correct hd φ hs
    obtain ⟨hc,v,hv,h₂,_⟩ := prepare_correct hd φ ht
    have he := hu.answer hv (relationDiagram hd) (by omega)
    rw [← h₁,← h₂] at he
    exact ⟨hb,hc,he,he.transport (duality hd).orderIso⟩
  contradiction

theorem monic_answer (hd : 2 ≤ d) (φ : K →+* ℂ) (b c : ℕ → K) :
    let z := (monicSystem d b).answer (monicSystem d c)
    z.Correct (atRelation hd (φ ∘ b)) (atRelation hd (φ ∘ c)) ∧
      z.Correct (atOutput hd (φ ∘ b)) (atOutput hd (φ ∘ c)) := by
  obtain ⟨u,hu,h₁,_⟩ := read_monic hd φ b
  obtain ⟨v,hv,h₂,_⟩ := read_monic hd φ c
  have he := hu.answer hv (relationDiagram hd) (by omega)
  rw [← h₁,← h₂] at he
  exact ⟨he,he.transport (duality hd).orderIso⟩

end FiniteHilbert.Moments
