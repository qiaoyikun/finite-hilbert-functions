import FiniteHilbert.MomentMonic
import FiniteHilbert.BinaryFormInputs

/-! A single shear selected over the input field handles every nonzero form. -/
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal FiniteHilbert.Presentation FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d j k : ℕ} {H : HF}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}

variable [DecidableEq K] [DecidableEq L] {b : ℕ → K} {s : ℕ}

def prepare (d : ℕ) (b : ℕ → K) : Option (System d K) :=
  (pivot? d b).map fun r : ℕ ↦ monicSystem d (normalizedAt d b (r : K))

theorem prepare_none (hd : 2 ≤ d) (φ : K →+* ℂ) :
    prepare d b = none ↔ ∀ j, j ≤ d → b j = 0 := by
  simp only [prepare,Option.map_eq_none_iff,zero_input hd φ]

theorem prepare_correct (hd : 2 ≤ d) (φ : K →+* ℂ) {S : System d K}
    (h : prepare d b = some S) :
    ∃ (hb : full (suffix d) (φ ∘ b) ≠ 0) (u : Fin d → ℂ),
      Represents φ S u ∧ atForm hd _ hb = (relationDiagram hd).map (-u) ∧
      (duality hd).dual (atForm hd _ hb) = (outputDiagram hd).map (-u) := by
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨u,hu,h₁,h₂⟩ := read_monic hd φ (normalizedAt d b (r : K))
  obtain ⟨e₁,e₂⟩ := pivot_vertices hd φ hr
  exact ⟨_,u,hu,e₁.trans h₁,e₂.trans h₂⟩

theorem prepared (hd : 2 ≤ d) (φ : K →+* ℂ) (hb : full (suffix d) (φ ∘ b) ≠ 0) :
    ∃ S, prepare d b = some S := by
  cases h : prepare d b with
  | none =>
    have hn : pivot? d b = none := Option.map_eq_none_iff.mp h
    exact (hb ((pivot_failure hd φ).mp hn)).elim
  | some S => exact ⟨S,rfl⟩

end FiniteHilbert.Moments
