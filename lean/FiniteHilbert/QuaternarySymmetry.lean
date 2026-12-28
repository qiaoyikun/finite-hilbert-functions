import FiniteHilbert.PencilRigidity
import FiniteHilbert.QuaternaryCommon

/-! The whole automorphism group acts only on the simple parameters. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open scoped Classical

open CofiniteDiagram

abbrev SelfIso := Classes [1,4,2] ≃o Classes [1,4,2]

theorem fixed_by (e : SelfIso) (i : Fin 21) : e (fixed i) = fixed i := by
  have hr : Symmetry.Rigid (exceptional (Classes [1,4,2])) := by
    rw [exceptional_eq]
    exact principal_rigid
  have h : fixed i ∈ exceptional (Classes [1,4,2]) := by
    rw [exceptional_eq,Set.mem_Iic]
    exact fixed_range.mp ⟨_,rfl⟩
  exact congrArg Subtype.val (hr (restrict e).2.val ⟨_,h⟩)

def typicalEquiv : Parameter ≃ typical (Classes [1,4,2]) :=
  Equiv.ofBijective (fun t ↦ ⟨generic t,(typical_iff _).mpr ⟨_,rfl⟩⟩) (by
    constructor
    · exact fun _ _ h ↦ generic_injective (congrArg Subtype.val h)
    rintro ⟨x,hx⟩
    obtain ⟨t,rfl⟩ := (typical_iff _).mp hx
    exact ⟨t,rfl⟩)

def onParameters (e : SelfIso) : Equiv.Perm Parameter :=
  typicalEquiv.trans ((restrict e).1.trans typicalEquiv.symm)

theorem generic_apply (e : SelfIso) (s : Parameter) :
    generic (onParameters e s) = e (generic s) := by
  change (typicalEquiv _).val = _
  rw [onParameters,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem onParameters_bijective : Function.Bijective onParameters := by
  constructor
  · intro e f h
    ext x
    rcases core_full x with ⟨i,rfl⟩|⟨s,rfl⟩
    · rw [fixed_by,fixed_by]
    rw [← generic_apply,← generic_apply,h]
  intro σ
  let t := typicalEquiv.symm.trans (σ.trans typicalEquiv)
  let m : Marked (Classes [1,4,2]) (Classes [1,4,2]) := ⟨OrderIso.refl _,fun _ ↦ Iff.rfl⟩
  refine ⟨CofiniteDiagram.extend t m,?_⟩
  apply Equiv.ext
  intro s
  apply generic_injective
  rw [generic_apply,extend_typical t m ((typical_iff _).mpr ⟨_,rfl⟩)]
  change (t (typicalEquiv s)).val = _
  unfold t
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply]
  rfl

def automorphisms : SelfIso ≃ Equiv.Perm Parameter :=
  Equiv.ofBijective onParameters onParameters_bijective

theorem composition (e f : SelfIso) :
    automorphisms (e.trans f) = automorphisms f * automorphisms e := by
  apply Equiv.ext
  intro t
  apply generic_injective
  change generic (onParameters (e.trans f) t) = generic (onParameters f (onParameters e t))
  rw [generic_apply,generic_apply,generic_apply,OrderIso.trans_apply]

end FiniteHilbert.Segre.Four
