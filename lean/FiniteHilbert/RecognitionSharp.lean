import FiniteHilbert.RecognitionSubset

/-!
# Sharpness of all six recognition criteria

Four explicit pairs obstruct every other subset of the data.
For the five data excluding the presentation dimension one can
even take all witnesses to have at least two vertices.
-/

noncomputable section
open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

open Datum
variable {S : Set Datum}

/-- The same four labels occur at length seven on a chain and a
five-vertex order. -/
theorem Determines.count (h : Determines S) : vertices ∈ S ∨ covers ∈ S := by
  by_contra hc
  have he := h.rows (.f4long 1 2 le_rfl le_rfl) (.f4zero 2 (by decide)) (by
    intro u hu
    cases u <;> first | rfl | exact (hc (.inl hu)).elim | exact (hc (.inr hu)).elim)
  exact (by decide : [1,2,2,1,1] ≠ [1,2,2,2]) he

/-- Two different full truncations have the same length. -/
theorem Determines.law_or_aut (h : Determines S) : law ∈ S ∨ aut ∈ S := by
  by_contra hc
  have he := h.rows (.f1 1 2 le_rfl (by decide)) (.f1 2 1 (by decide) le_rfl) (by
    intro u hu
    cases u <;> first | rfl | exact (hc (.inl hu)).elim | exact (hc (.inr hu)).elim)
  exact (by decide : [1,1,1] ≠ [1,2]) he

/-- Square-zero radicals of different dimensions have law orbit a point. -/
theorem Determines.length_or_aut (h : Determines S) : length ∈ S ∨ aut ∈ S := by
  by_contra hc
  have he := h.rows (.f1 1 1 le_rfl le_rfl) (.f1 2 1 (by decide) le_rfl) (by
    intro u hu
    cases u <;> first | rfl | exact (hc (.inl hu)).elim | exact (hc (.inr hu)).elim)
  exact (by decide : [1,1] ≠ [1,2]) he

/-- Both automorphism groups have dimension four. -/
theorem Determines.length_or_law (h : Determines S) : length ∈ S ∨ law ∈ S := by
  by_contra hc
  have he := h.rows (.f1 2 1 (by decide) le_rfl) (.f1 1 4 le_rfl (by decide)) (by
    intro u hu
    cases u <;> first | rfl | exact (hc (.inl hu)).elim | exact (hc (.inr hu)).elim)
  exact (by decide : [1,2] ≠ [1,1,1,1,1]) he

theorem determines_iff (S : Set Datum) : Determines S ↔ Sufficient S := by
  refine ⟨fun h ↦ ⟨h.count,?_⟩,Sufficient.determines⟩
  by_cases hl : length ∈ S
  · rcases h.law_or_aut with ho | hr
    · exact .inr (.inl ⟨hl,ho⟩)
    exact .inl ⟨hl,hr⟩
  exact .inr (.inr ⟨h.length_or_law.resolve_left hl,h.length_or_aut.resolve_left hl⟩)

end FiniteHilbert.Recognition
