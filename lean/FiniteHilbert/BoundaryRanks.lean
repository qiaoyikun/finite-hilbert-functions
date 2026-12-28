import FiniteHilbert.BoundaryComponents
import FiniteHilbert.ClosureDimensions

/-!
# Dimensions of components of orbit boundaries

The hypothesis of finite branching is local at the source.
No finiteness hypothesis is imposed on the ambient space of classes.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H : HF}

/-- Use ambient coordinates to measure a component of the relative law boundary. -/
def lawComponentDim (a : Classes H) (U : ↥(irreducibleComponents (lawBoundary a))) :=
  lawDim (LawSpace.val '' (Subtype.val '' U.val))

/-- Use the Grassmannian dimension of the corresponding set of ideals. -/
def idealComponentDim (a : Classes H) (U : ↥(irreducibleComponents (idealBoundary a))) :=
  idealDim H (Presentation.Space.J '' (Subtype.val '' U.val))

def PureLawBoundary (a : Classes H) : Prop :=
  ∀ U V, lawComponentDim a U = lawComponentDim a V

def PureIdealBoundary (a : Classes H) : Prop :=
  ∀ U V, idealComponentDim a U = idealComponentDim a V

def EqualTargets (a : Classes H) : Prop :=
  ∀ b c, Arrow a b → Arrow a c → orbitDimension b = orbitDimension c

variable (a : Classes H) [Finite (Targets a)]

theorem law_target_dim (b : Targets a) :
    lawComponentDim a (targetLaws a b) = natDim (orbitDimension b.val) := by
  have hi : LawSpace.classOf ⁻¹' Set.Iic b.val ⊆ lawBoundary a :=
    Set.preimage_mono (Set.Iic_subset_Iio.mpr b.property.lt)
  have he : Subtype.val '' (targetLaws a b).val = LawSpace.classOf ⁻¹' Set.Iic b.val :=
    (Subtype.image_preimage_coe (lawBoundary a) _).trans (Set.inter_eq_right.mpr hi)
  rw [lawComponentDim,he,LawSpace.val_image,← closure_singleton,lawDim_closure_classes,
    Presentation.laws_singleton,orbitDimension_spec]

theorem ideal_target_dim (b : Targets a) :
    idealComponentDim a (targetIdeals a b) =
      natDim (Presentation.fiberDimension b.val) := by
  have hi : Presentation.classOf ⁻¹' Set.Iic b.val ⊆ idealBoundary a :=
    Set.preimage_mono (Set.Iic_subset_Iio.mpr b.property.lt)
  have he : Subtype.val '' (targetIdeals a b).val = Presentation.classOf ⁻¹' Set.Iic b.val :=
    (Subtype.image_preimage_coe (idealBoundary a) _).trans (Set.inter_eq_right.mpr hi)
  rw [idealComponentDim,he]
  change Presentation.familyDimension (Set.Iic b.val) = _
  rw [← closure_singleton,Presentation.familyDimension_closure]
  exact Presentation.fiberDimension_spec b.val

theorem law_pure_iff : PureLawBoundary a ↔ EqualTargets a := by
  constructor
  · intro h x y hx hy
    have he := h (targetLaws a ⟨x,hx⟩) (targetLaws a ⟨y,hy⟩)
    rw [law_target_dim,law_target_dim] at he
    exact natDim_injective he
  intro h U V
  obtain ⟨b,rfl⟩ := (targetLaws a).surjective U
  obtain ⟨c,rfl⟩ := (targetLaws a).surjective V
  rw [law_target_dim,law_target_dim,h _ _ b.property c.property]

theorem ideal_pure_iff : PureIdealBoundary a ↔ EqualTargets a := by
  constructor
  · intro h x y hx hy
    have he := h (targetIdeals a ⟨x,hx⟩) (targetIdeals a ⟨y,hy⟩)
    rw [ideal_target_dim,ideal_target_dim] at he
    rw [Presentation.orbit_shift,Presentation.orbit_shift,natDim_injective he]
  intro h U V
  obtain ⟨b,rfl⟩ := (targetIdeals a).surjective U
  obtain ⟨c,rfl⟩ := (targetIdeals a).surjective V
  have he := h _ _ b.property c.property
  rw [Presentation.orbit_shift,Presentation.orbit_shift] at he
  rw [ideal_target_dim,ideal_target_dim,Nat.add_right_cancel he]

end FiniteHilbert.Moduli
