import FiniteHilbert.MomentLocal
import FiniteHilbert.MomentInput

/-! The local report is the same for both terminal Hilbert functions. -/
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal FiniteHilbert.Presentation FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d j k : ℕ} {H : HF}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}

variable [DecidableEq K] {b : ℕ → K}

def inspect? (d : ℕ) (b : ℕ → K) : Option (Incidence d) :=
  (prepare d b).map System.incidence

theorem inspect_none (hd : 2 ≤ d) (φ : K →+* ℂ) :
    inspect? d b = none ↔ ∀ j ≤ d, b j = 0 := by
  rw [inspect?,Option.map_eq_none_iff,prepare_none hd φ]

theorem inspect_correct (hd : 2 ≤ d) (φ : K →+* ℂ)
    {s : Incidence d} (h : inspect? d b = some s) :
    ∃ hb : full (suffix d) (φ ∘ b) ≠ 0,
      let A := atForm hd _ hb
      Describes (relationDiagram hd) s A ∧
        Describes (outputDiagram hd) s ((duality hd).dual A) := by
  obtain ⟨S,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hb,u,hu,h₁,h₂⟩ := prepare_correct hd φ hs
  refine ⟨hb,?_⟩
  dsimp only
  rw [h₂,h₁]
  exact ⟨hu.local_data _ (by omega),hu.local_data _ (by omega)⟩

theorem monic_inspect (hd : 2 ≤ d) (φ : K →+* ℂ) (b : ℕ → K) :
    let s := (monicSystem d b).incidence
    Describes (relationDiagram hd) s (atRelation hd (φ ∘ b)) ∧
      Describes (outputDiagram hd) s (atOutput hd (φ ∘ b)) := by
  obtain ⟨u,hu,h₁,h₂⟩ := read_monic hd φ b
  dsimp only
  rw [h₁,h₂]
  exact ⟨hu.local_data _ (by omega),hu.local_data _ (by omega)⟩

end FiniteHilbert.Moments
