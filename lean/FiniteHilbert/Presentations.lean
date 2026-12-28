import FiniteHilbert.PresentationComponents
import FiniteHilbert.Classification

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

/-!
# Closed orbits and components in the Grassmannian locus
-/

variable {H : HF}

theorem closed_fiber_iff (a : Classes H) : IsClosed (fiber a) ↔ IsMin a := by
  constructor
  · intro h b hb
    obtain ⟨K,hk⟩ := classOf_surjective H b
    have hv := (mem_orbit_closure K a).mpr (hk.symm ▸ hb)
    rw [h.closure_eq] at hv
    exact le_of_eq ((show classOf K = a from hv).symm.trans hk)
  intro h
  refine isClosed_of_closure_subset fun K hk ↦ ?_
  have he := (mem_orbit_closure K a).mp hk
  exact le_antisymm he (h he)

def closedEquiv (H : HF) :
    {a : Classes H // IsClosed (fiber a)} ≃ {a : Classes H // IsMin a} :=
  Equiv.subtypeEquiv (Equiv.refl _) closed_fiber_iff

theorem component_iff [Finite (Classes H)] (a : Classes H) :
    closure (fiber a) ∈ irreducibleComponents (Space H) ↔ IsMax a := by
  rw [← component_iff_max]
  constructor
  · intro h
    rw [← toLaws_closure]
    exact component_toLaws h
  intro h
  rw [← toIdeals_closure]
  exact component_toIdeals h

/-- In finite type the components are precisely the closures of
the maximal orbits. The equivalence specifies the actual subsets. -/
def maximaEquiv (H : HF) [Finite (Classes H)] :
    {a : Classes H // IsMax a} ≃ ↥(irreducibleComponents (Space H)) :=
  (componentEquiv H).trans (componentsEquiv H)

theorem maximaEquiv_apply [Finite (Classes H)] (a : {a : Classes H // IsMax a}) :
    (maximaEquiv H a).val = closure (fiber a.val) := toIdeals_closure _

theorem components_eq [Finite (Classes H)] :
    irreducibleComponents (Space H) =
      Set.range (fun a : {a : Classes H // IsMax a} ↦ closure (fiber a.val)) := by
  ext U
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (maximaEquiv H).surjective ⟨U,h⟩
    exact ⟨a,(maximaEquiv_apply a).symm.trans (congrArg Subtype.val ha)⟩
  rintro ⟨a,rfl⟩
  exact (component_iff _).mpr a.property

end FiniteHilbert.Presentation

namespace FiniteHilbert
open Presentation

/-- Corollary 1.2 in the locus of ideals, for the full substitution group. -/
theorem presentation_corollary {H : HF} (r : Row H) :
    Nat.card {a : Classes H // IsClosed (fiber a)} = 1 ∧
    (IsIrreducible (Set.univ : Set (Space H)) ↔ ¬Exceptional H) ∧
    (Nat.card ↥(irreducibleComponents (Space H)) = 2 ↔ Exceptional H) ∧
    (Nat.card ↥(irreducibleComponents (Space H)) = 1 ↔ ¬Exceptional H) := by
  rw [Nat.card_congr (closedEquiv H),← Nat.card_congr (componentsEquiv H),r.components]
  exact ⟨r.counts.minima,(space_irreducible H).trans (law_corollary r).2.2.1,
    r.two_iff,r.one_iff⟩

end FiniteHilbert
