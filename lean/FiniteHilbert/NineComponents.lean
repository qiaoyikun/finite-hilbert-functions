import FiniteHilbert.Downset
import FiniteHilbert.FiniteUnions
import FiniteHilbert.Presentations

/-!
# The two components in F9 with a positive tail

For H = (1,3,2,1^(s+1)), the components have dense orbits R2 and S1.
Their set-theoretic intersection in the fixed-function locus is the
irreducible orbit closure of B2. All counts refer to unmarked algebras.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Nine

open Presentation

def point (s : ℕ) (i : Fin 18) : Classes (F s) := diagram s (Fixed.f9tail.enum i)

abbrev R₂ (s : ℕ) := point s 0
abbrev S₁ (s : ℕ) := point s 1
abbrev B₂ (s : ℕ) := point s 8

variable (s : ℕ)

theorem union (a : Classes (F s)) : a ≤ R₂ s ∨ a ≤ S₁ s := by
  have h : ∀ j : Fin 18, (j = 0 ∨ j ∈ Fixed.f9tail.below 0) ∨
      (j = 1 ∨ j ∈ Fixed.f9tail.below 1) := by decide
  obtain ⟨v,rfl⟩ := (diagram s).surjective a
  simp only [R₂,S₁,point,OrderIso.le_iff_le]
  exact h v.idx

theorem intersection (a : Classes (F s)) : a ≤ R₂ s ∧ a ≤ S₁ s ↔ a ≤ B₂ s := by
  have h : ∀ j : Fin 18, (j = 0 ∨ j ∈ Fixed.f9tail.below 0) ∧
      (j = 1 ∨ j ∈ Fixed.f9tail.below 1) ↔ (j = 8 ∨ j ∈ Fixed.f9tail.below 8) := by decide
  obtain ⟨v,rfl⟩ := (diagram s).surjective a
  simp only [R₂,S₁,B₂,point,OrderIso.le_iff_le]
  exact h v.idx

theorem maxima : IsMax (R₂ s) ∧ IsMax (S₁ s) ∧ R₂ s ≠ S₁ s := by
  simp only [R₂,S₁,point,OrderIso.isMax_apply,Fixed.f9tail.max_iff,ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  change (∀ i, (0 : Fin 18) ∉ Fixed.f9tail.below i) ∧
    (∀ i, (1 : Fin 18) ∉ Fixed.f9tail.below i) ∧ (0 : Fin 18) ≠ 1
  decide

theorem down_counts :
    downCounts (R₂ s) = (14,23) ∧ downCounts (S₁ s) = (12,18) ∧
      downCounts (B₂ s) = (8,10) := by
  simp only [R₂,S₁,B₂,point,downCounts_congr,SmallOrder.down_counts]
  decide

theorem max_iff (a : Classes (F s)) : IsMax a ↔ a = R₂ s ∨ a = S₁ s := by
  constructor
  · intro ha
    exact (union s a).imp (fun h ↦ le_antisymm h (ha h)) (fun h ↦ le_antisymm h (ha h))
  rintro (rfl | rfl)
  · exact (maxima s).1
  exact (maxima s).2.1

theorem law_components (U : Set (Law (radicalDim (F s)))) :
    Maximal (IrreducibleIn (F s)) U ↔ U = orbitClosure (R₂ s) ∨ U = orbitClosure (S₁ s) := by
  letI := Finite.of_equiv _ (diagram s).toEquiv
  constructor
  · intro hu
    obtain ⟨⟨a,ha⟩,e⟩ := (componentEquiv (F s)).surjective ⟨U,hu⟩
    have he : orbitClosure a = U := congrArg Subtype.val e
    rw [← he]
    exact ((max_iff s a).mp ha).imp (congrArg orbitClosure) (congrArg orbitClosure)
  rintro (rfl | rfl)
  · exact (component_iff_max _).mpr (maxima s).1
  exact (component_iff_max _).mpr (maxima s).2.1

theorem ideal_components (U : Set (Space (F s))) :
    U ∈ irreducibleComponents (Space (F s)) ↔
      U = closure (fiber (R₂ s)) ∨ U = closure (fiber (S₁ s)) := by
  letI := Finite.of_equiv _ (diagram s).toEquiv
  constructor
  · rw [components_eq]
    rintro ⟨⟨a,ha⟩,rfl⟩
    exact ((max_iff s a).mp ha).imp (congrArg (fun b ↦ closure (fiber b)))
      (congrArg (fun b ↦ closure (fiber b)))
  rintro (rfl | rfl)
  · exact (component_iff _).mpr (maxima s).1
  exact (component_iff _).mpr (maxima s).2.1

/-- Set-theoretic assertions in the two relative topologies. -/
theorem component_intersection :
    orbitClosure (R₂ s) ∪ orbitClosure (S₁ s) = HilbertModality.X (F s) ∧
    orbitClosure (R₂ s) ∩ orbitClosure (S₁ s) = orbitClosure (B₂ s) ∧
    IrreducibleIn (F s) (orbitClosure (R₂ s) ∩ orbitClosure (S₁ s)) ∧
    closure (fiber (R₂ s)) ∪ closure (fiber (S₁ s)) = Set.univ ∧
    closure (fiber (R₂ s)) ∩ closure (fiber (S₁ s)) = closure (fiber (B₂ s)) ∧
    IsIrreducible (closure (fiber (R₂ s)) ∩ closure (fiber (S₁ s))) := by
  have hl := (law_intersection_iff _ _ _).mpr (intersection s)
  have hi := (intersection_iff _ _ _).mpr (intersection s)
  refine ⟨law_union_eq (union s),hl,?_,union_eq (union s),hi,?_⟩
  · rw [hl]
    exact orbitClosure_irreducible _
  rw [hi]
  exact (fiber_irreducible _).closure

end FiniteHilbert.Nine
