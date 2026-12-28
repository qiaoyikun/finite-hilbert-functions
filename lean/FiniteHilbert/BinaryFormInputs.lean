import FiniteHilbert.BinaryFormSearch
import FiniteHilbert.BinaryInputs

/-!
# Both vertices attached to a homogeneous input
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

def atForm (hd : 2 ≤ d) (b : ℕ → ℂ) (hb : full (suffix d) b ≠ 0) : Classes (relations d) :=
  (single hd).point hb

theorem atForm_normalized (hd : 2 ≤ d) {b : ℕ → ℂ} (hb : full (suffix d) b ≠ 0)
    {s : ℂ} (ha : coeffAt d b s 0 ≠ 0) :
    atForm hd b hb = atRelation hd (normalizedAt d b s) := by
  have h := normalized_point (s := s) (single hd) hb (by simpa only [deg_suffix hd] using ha)
  rw [deg_suffix hd] at h
  exact h

variable {K : Type*} [Field K] [DecidableEq K] {b : ℕ → K} {s : ℕ}

theorem nonzero_of_pivot (hd : 2 ≤ d) (ι : K →+* ℂ) (hs : pivot? d b = some s) :
    full (suffix d) (ι ∘ b) ≠ 0 := fun h ↦ by
  rw [(pivot_failure hd ι).mpr h] at hs
  contradiction

theorem pivot_vertices (hd : 2 ≤ d) (ι : K →+* ℂ) (hs : pivot? d b = some s) :
    let a := atForm hd (ι ∘ b) (nonzero_of_pivot hd ι hs)
    let t := ι ∘ normalizedAt d b (s : K)
    a = atRelation hd t ∧ (duality hd).dual a = atOutput hd t := by
  dsimp only
  rw [normalizedAt_map,atForm_normalized hd _ (s := ι (s : K)) (by
    rw [← coeffAt_map]
    exact (map_ne_zero ι).mpr (pivot_some hs).2)]
  exact ⟨rfl,rfl⟩

end FiniteHilbert.BinaryForms
