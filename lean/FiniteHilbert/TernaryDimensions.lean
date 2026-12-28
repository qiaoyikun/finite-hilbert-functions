import FiniteHilbert.TernaryGap
import FiniteHilbert.TernaryDiagram
import FiniteHilbert.BottomGap
import FiniteHilbert.FixedRanks

/-! Dimensions of all ten F12 classes and the codimension-two cover. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Twelve
open Fixed Presentation

theorem steps : UnitSteps (fun v : f12.Vertex ↦ level v.idx) := f12.steps level (by decide)

theorem presentation_eq (s : ℕ) (i : Fin 10) :
    fiberDimension (diagram s (f12.enum i)) =
      finrank ℂ (range (relations (basis s).some (rep i))) :=
  ((words (basis s).some (rep i)).fiber_rank (H := HilbertModality.Ternary.F s) rfl
    (mem _ _)).trans (rank_eq _ _)

theorem next_label (x : f12.Vertex) (h : f12.enum 9 ⋖ x) : x = f12.enum 8 := by
  have hs : ∀ i, 9 ∈ f12.children i → i = 8 := by decide
  exact f12.enum.symm.injective (hs _ ((f12.edge_iff _ _).mp h))

theorem dimensions (s : ℕ) (x : f12.Vertex) :
    fiberDimension (diagram s x) = withGap (2*(s+2)) 1 (level x.idx) := by
  have hf := (fiberDimension_strictMono _).comp (diagram s).strictMono
  refine steps.squeeze_gap hf f12_bottom f12_top rfl ?_ ?_ ?_ x
  · rw [Function.comp_apply,presentation_eq]
    apply at_zero
    intro a b
    unfold Pair.entry
    split <;> rfl
  · intro i h
    rw [next_label i h,Function.comp_apply,presentation_eq]
    exact next_lower _
  rw [Function.comp_apply,presentation_eq]
  exact upper _ _

theorem dimension_list (s : ℕ) (i : Fin 10) :
    fiberDimension (diagram s (f12.enum i)) = 2*(s+2) + pairDimension i := by
  rw [dimensions]
  change withGap _ _ (level i) = _
  rw [withGap,Nat.add_assoc]
  congr 1
  fin_cases i <;> rfl

theorem drop (s : ℕ) {x y : f12.Vertex} (h : y ⋖ x) :
    orbitDimension (diagram s x) - orbitDimension (diagram s y) =
      if y = f12.enum 9 then 2 else 1 := by
  rw [gap_drop _ steps (dimensions s) h]
  have he : level y.idx = 0 ↔ y = f12.enum 9 := by
    have : ∀ i, level i = 0 ↔ i = 9 := by decide
    rw [this]
    exact f12.enum.symm.injective.eq_iff
  by_cases hj : y = f12.enum 9
  · rw [if_pos (he.mpr hj),if_pos hj]
  rw [if_neg (mt he.mp hj),if_neg hj]

theorem exceptional (s : ℕ) (x y : Classes (HilbertModality.Ternary.F s)) (h : Arrow x y) :
    orbitDimension x - orbitDimension y = 2 ↔
      x = diagram s (f12.enum 8) ∧ y = diagram s (f12.enum 9) := by
  obtain ⟨i,rfl⟩ := (diagram s).surjective x
  obtain ⟨j,rfl⟩ := (diagram s).surjective y
  have he := (apply_covBy_apply_iff (diagram s)).mp h
  rw [drop s he,(diagram s).injective.eq_iff,(diagram s).injective.eq_iff]
  by_cases hj : j = f12.enum 9
  · subst j; simp [next_label i he]
  simp [hj]

end FiniteHilbert.Twelve
