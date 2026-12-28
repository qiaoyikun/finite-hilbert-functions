import FiniteHilbert.ClassTopology

/-! Irreducibility for open quotients with irreducible fibres. -/

noncomputable section
open HilbertModality Topology
namespace FiniteHilbert

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- For an open quotient with irreducible fibres, an arbitrary subset
of the quotient is irreducible exactly when its preimage is. -/
theorem irreducible_preimage (hq : IsQuotientMap f) (ho : IsOpenMap f)
    (hf : ∀ y, IsIrreducible (f ⁻¹' {y})) (S : Set Y) :
    IsIrreducible (f ⁻¹' S) ↔ IsIrreducible S := by
  constructor
  · intro h
    have he := h.image f hq.continuous.continuousOn
    rwa [Set.image_preimage_eq S hq.surjective] at he
  intro h
  refine ⟨h.1.preimage hq.surjective,?_⟩
  rintro U V hU hV ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  obtain ⟨y,hy,⟨c,hc,he⟩,d,hd,he'⟩ := h.2 _ _ (ho U hU) (ho V hV)
    ⟨f a,ha,a,ha',rfl⟩ ⟨f b,hb,b,hb',rfl⟩
  obtain ⟨x,(hx : f x = y),hu,hv⟩ := (hf y).2 _ _ hU hV ⟨c,he,hc⟩ ⟨d,he',hd⟩
  exact ⟨x,show f x ∈ S from hx.symm ▸ hy,hu,hv⟩

variable (hq : IsQuotientMap f) (ho : IsOpenMap f) (hf : ∀ y, IsIrreducible (f ⁻¹' {y}))

include hq ho hf in
theorem image_component {U : Set X} (h : U ∈ irreducibleComponents X) :
    f '' U ∈ irreducibleComponents Y := by
  refine ⟨h.1.image f hq.continuous.continuousOn,?_⟩
  intro V hv hi
  have he := h.2 ((irreducible_preimage hq ho hf V).mpr hv) (Set.image_subset_iff.mp hi)
  simpa only [Set.image_preimage_eq _ hq.surjective] using Set.image_mono (f := f) he

include hq ho hf in
theorem preimage_component {V : Set Y} (h : V ∈ irreducibleComponents Y) :
    f ⁻¹' V ∈ irreducibleComponents X := by
  refine ⟨(irreducible_preimage hq ho hf V).mpr h.1,?_⟩
  intro U hu hi
  have he := Set.image_mono (f := f) hi
  rw [Set.image_preimage_eq _ hq.surjective] at he
  exact Set.image_subset_iff.mp (h.2 (hu.image f hq.continuous.continuousOn) he)

def quotientComponents (f : X → Y) (hq : IsQuotientMap f) (ho : IsOpenMap f)
    (hf : ∀ y, IsIrreducible (f ⁻¹' {y})) :
    ↥(irreducibleComponents X) ≃ ↥(irreducibleComponents Y) where
  toFun U := ⟨f '' U.val,image_component hq ho hf U.property⟩
  invFun V := ⟨f ⁻¹' V.val,preimage_component hq ho hf V.property⟩
  left_inv U := Subtype.ext <| Set.Subset.antisymm
    (U.property.2 ((irreducible_preimage hq ho hf _).mpr (image_component hq ho hf U.property).1)
      (Set.subset_preimage_image f U.val)) (Set.subset_preimage_image _ _)
  right_inv _ := Subtype.ext (Set.image_preimage_eq _ hq.surjective)

end

namespace Moduli

variable {H : HF}

/-- No assumption on the cardinality of the class space. -/
def idealComponents (H : HF) : ↥(irreducibleComponents (Presentation.Space H)) ≃
    ↥(irreducibleComponents (Classes H)) :=
  quotientComponents _ (quotient_ideals H) (open_ideals H) Presentation.fiber_irreducible

theorem law_fiber (a : Classes H) : IsIrreducible (LawSpace.classOf ⁻¹' {a}) := by
  rw [LawSpace.irreducible,LawSpace.val_image,Presentation.laws_singleton]
  exact orbit_prime _

def lawComponents (H : HF) : ↥(irreducibleComponents (LawSpace H)) ≃
    ↥(irreducibleComponents (Classes H)) :=
  quotientComponents _ (quotient_laws H) (open_laws H) law_fiber

theorem class_irreducible {S : Set (Classes H)} (hs : S.Finite) :
    IsIrreducible S ↔ ∃ a, IsGreatest S a :=
  (irreducible_preimage (quotient_ideals H) (open_ideals H) Presentation.fiber_irreducible S).symm.trans
    (Presentation.irreducible_iff_greatest hs)

end Moduli
end FiniteHilbert
