import FiniteHilbert.SegreQuartic
import FiniteHilbert.SegreSimple

/-! A common parameter for simple quaternary pencils and square-free binary quartics. -/
noncomputable section
open HilbertModality FiniteHilbert.TerminalQuartic FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four

open scoped Classical

def generic (t : Parameter) : Classes [1,4,2] :=
  simple (roots_of_parameter t).choose_spec.1

theorem generic_eq {u : Vec 4} (hu : Function.Injective u) (t : Parameter) :
    simple hu = generic t ↔ quartic.map u = diagram (.regular t.val) := by
  rw [generic,simple_eq quartic,(roots_of_parameter t).choose_spec.2]

theorem generic_injective : Function.Injective generic := by
  intro t s he
  have hh := (generic_eq (roots_of_parameter t).choose_spec.1 s).mp he
  rw [(roots_of_parameter t).choose_spec.2] at hh
  exact Subtype.ext (Vertex.regular.inj (diagram.injective hh))

theorem generic_ne (t : Parameter) (i : Fin 12) : generic t ≠ discrete i :=
  simple_ne _ i

theorem regular_classes (a : Classes [1,4,2]) :
    a ∉ SingularPencil.locus 4 ↔ (∃ i, a = discrete i) ∨ ∃ t, a = generic t := by
  rw [regular_cases]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨t,he⟩ := parameter_of_roots hu
    exact ⟨t,(generic_eq hu t).mpr he⟩
  rintro ⟨t,rfl⟩
  exact ⟨_,(roots_of_parameter t).choose_spec.1,rfl⟩

end FiniteHilbert.Segre.Four
