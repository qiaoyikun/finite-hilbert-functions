import FiniteHilbert.QuaternarySymmetry
import FiniteHilbert.QuaternaryDimensions

/-! All identifications of the dual orders preserve the presentation labels. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open scoped Classical

open SingularPencil.FourVariables

abbrev Identification := Classes [1,4,2] ≃o Classes [1,4,8]

def identifications : Identification ≃ Equiv.Perm Parameter :=
  (show Identification ≃ SelfIso from
    { toFun := fun e ↦ e.trans polar.symm
      invFun := fun e ↦ e.trans polar
      left_inv := fun e ↦ OrderIso.ext (funext fun x ↦ polar.apply_symm_apply (e x))
      right_inv := fun e ↦ OrderIso.ext (funext fun x ↦ polar.symm_apply_apply (e x)) }).trans
    automorphisms

theorem match_fixed (e : Identification) (i : Fin 21) :
    e (fixed i) = polar (fixed i) := by
  have he : polar.symm (e (fixed i)) = _ := fixed_by (e.trans polar.symm) i
  apply polar.symm.injective
  rw [OrderIso.symm_apply_apply,he]

theorem match_generic (e : Identification) (t : Parameter) :
    e (generic t) = polar (generic (identifications e t)) := by
  have he : generic (identifications e t) = polar.symm (e (generic t)) :=
    generic_apply (e.trans polar.symm) t
  rw [he,OrderIso.apply_symm_apply]

theorem dual_iff_identity (e : Identification) :
    (∀ x, SymSq.DualPair x (e x)) ↔ identifications e = 1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro t
    apply generic_injective
    apply polar.injective
    rw [← match_generic]
    exact (h _).unique (polar_pair _)
  intro h x
  rcases core_full x with ⟨i,rfl⟩|⟨t,rfl⟩
  · rw [match_fixed]
    exact polar_pair _
  rw [match_generic,h]
  exact polar_pair _

theorem shifts (e : Identification) (x : Classes [1,4,2]) :
    Presentation.fiberDimension (e x) = Presentation.fiberDimension x ∧
    orbitDimension (e x) = orbitDimension x + 84 ∧
    derivations (e x) = derivations x + 24 := by
  obtain ⟨u,v,hx,he,hd⟩ : ∃ u v, x = diagram u ∧ e x = dualDiagram v ∧
      dimension u = dimension v := by
    rcases core_full x with ⟨i,rfl⟩|⟨t,rfl⟩
    · exact ⟨.core i,.core i,rfl,match_fixed e i,rfl⟩
    exact ⟨.moving t,.moving (identifications e t),rfl,match_generic e t,rfl⟩
  rw [he,hx,dual_dimensions,dimensions]
  have h := law_dimensions u
  have k := law_dimensions v
  have := dimension_bound v
  omega

end FiniteHilbert.Segre.Four
