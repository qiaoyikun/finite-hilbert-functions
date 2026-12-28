import FiniteHilbert.LongScalarValues
import FiniteHilbert.LongScalarDescent

/-! A field of definition test with the canonical list, valid for arbitrary subfields. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.Weights
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n r l d e : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {u : Vec r} {v : Vec l}

open FiniteHilbert.Parameters
variable (hd : 2 ≤ d) (hl : d < e)


open Descent

theorem coordinate_form (k : Subfield ℂ) (A : Classes (hilbert d e)) :
    HasForm k A ↔ ∀ i, coordinates hd hl A i ∈ k := by
  rw [descent_iff_fixed hd hl]
  constructor
  · intro h i
    apply fixed_iff_mem.mp
    intro σ hσ
    have he := twist_coordinates hd hl σ A
    rw [h σ hσ] at he
    exact congrFun he.symm i
  intro h σ hσ
  apply coordinates_injective hd hl
  rw [twist_coordinates]
  exact funext fun i ↦ hσ.1 _ (h i)

theorem canonical_form [DecidableEq K] (h : Reads φ (d-2) a p) (k : Subfield ℂ) :
    HasForm k (atPolynomial hd hl.le p) ↔ ∀ i, i ≤ d-2 → φ (canonical (d-2) a i) ∈ k := by
  rw [coordinate_form hd hl,(coordinate_spec hd hl _ h).mpr rfl]
  exact ⟨fun hs i hi ↦ hs ⟨i,by omega⟩,fun hs i ↦ hs _ (by omega)⟩

end FiniteHilbert.LongScalar
