import FiniteHilbert.QuotientComponents
import Mathlib.Topology.NoetherianSpace

/-!
# Noetherian spaces of laws and classes

Every union of classes has finitely many irreducible components,
with the same components in both geometric models.
-/

noncomputable section
open HilbertModality TopologicalSpace Topology
namespace FiniteHilbert

namespace LawSpace

instance noetherian (H : HF) : NoetherianSpace (LawSpace H) := by
  let I : Opens (LawSpace H) → Ideal (LawPoly (radicalDim H)) :=
    fun U ↦ equations (val '' (U : Set (LawSpace H))ᶜ)
  have hm : StrictMono I := by
    intro U V h
    apply lt_of_le_not_ge (equations_anti (Set.image_mono (Set.compl_subset_compl.mpr h.le)))
    intro he
    apply h.not_ge
    apply Set.compl_subset_compl.mp
    intro b hb
    rw [← V.isOpen.isClosed_compl.closure_eq,mem_closure]
    exact subset_lawClosure_iff.mpr he (Set.mem_image_of_mem val hb)
  letI : WellFoundedGT (Ideal (LawPoly (radicalDim H))) :=
    IsNoetherian.wellFoundedGT inferInstance
  exact hm.wellFoundedGT

end LawSpace

namespace Moduli

scoped instance noetherian (H : HF) : NoetherianSpace (Classes H) :=
  noetherianSpace_of_surjective _ (quotient_laws H).continuous (LawSpace.surjective H)

theorem components_finite {H : HF} (S : Set (Classes H)) :
    (irreducibleComponents S).Finite :=
  NoetherianSpace.finite_irreducibleComponents

end Moduli

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem irreducible_image_iff (hf : IsInducing f) (U : Set X) :
    IsIrreducible (f '' U) ↔ IsIrreducible U := by
  refine ⟨fun h ↦ ⟨Set.image_nonempty.mp h.1,?_⟩,fun h ↦ h.image f hf.continuous.continuousOn⟩
  rintro A B hA hB ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  obtain ⟨A,hU,rfl⟩ := hf.isOpen_iff.mp hA
  obtain ⟨B,hV,rfl⟩ := hf.isOpen_iff.mp hB
  obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := h.2 _ _ hU hV
    ⟨_,Set.mem_image_of_mem _ ha,ha'⟩ ⟨_,Set.mem_image_of_mem _ hb,hb'⟩
  exact ⟨z,hz,hz'⟩

omit [TopologicalSpace Y] in
theorem restriction_fiber (hf : ∀ y, IsIrreducible (f ⁻¹' {y}))
    (S : Set Y) (y : S) : IsIrreducible (S.restrictPreimage f ⁻¹' {y}) := by
  rw [← irreducible_image_iff IsInducing.subtypeVal]
  have he : Subtype.val '' (S.restrictPreimage f ⁻¹' {y}) = f ⁻¹' {y.val} := by
    ext x
    constructor
    · rintro ⟨u,(h : S.restrictPreimage f u = y),rfl⟩
      exact congrArg Subtype.val h
    intro h
    exact ⟨⟨x,show f x ∈ S from (show f x = y.val from h).symm ▸ y.property⟩,
      Subtype.ext h,rfl⟩
  rw [he]
  exact hf _

def subsetComponents (hq : IsQuotientMap f) (ho : IsOpenMap f)
    (hf : ∀ y, IsIrreducible (f ⁻¹' {y})) (S : Set Y) :
    ↥(irreducibleComponents (f ⁻¹' S)) ≃ ↥(irreducibleComponents S) :=
  quotientComponents (S.restrictPreimage f)
    ((ho.restrictPreimage S).isQuotientMap hq.continuous.restrictPreimage
      (S.restrictPreimage_surjective hq.surjective))
    (ho.restrictPreimage S) (restriction_fiber hf S)

end

namespace Moduli

variable {H : HF}

def lawSubsetComponents (S : Set (Classes H)) :
    ↥(irreducibleComponents (LawSpace.classOf ⁻¹' S)) ≃ ↥(irreducibleComponents S) :=
  subsetComponents (quotient_laws H) (open_laws H) law_fiber S

def idealSubsetComponents (S : Set (Classes H)) :
    ↥(irreducibleComponents (Presentation.classOf ⁻¹' S)) ≃ ↥(irreducibleComponents S) :=
  subsetComponents (quotient_ideals H) (open_ideals H) Presentation.fiber_irreducible S

theorem law_components_finite (S : Set (Classes H)) :
    (irreducibleComponents (LawSpace.classOf ⁻¹' S)).Finite := by
  letI := (components_finite S).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (lawSubsetComponents S).symm)

theorem ideal_components_finite (S : Set (Classes H)) :
    (irreducibleComponents (Presentation.classOf ⁻¹' S)).Finite := by
  letI := (components_finite S).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (idealSubsetComponents S).symm)

end Moduli

end FiniteHilbert
