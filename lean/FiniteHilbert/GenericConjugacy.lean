import FiniteHilbert.DenseConjugates
import FiniteHilbert.TupleConjugacy

/-!
# Uniqueness of a dense field-automorphism orbit

Each polynomial in the invariant codes distinguishes a constructible
family of classes. Two dense conjugacy orbits have identical vanishing
tests over the base field and hence coincide.
-/

noncomputable section
open HilbertModality MvPolynomial FiniteHilbert.Moduli FiniteHilbert.Presentation
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {S : Set (Classes H)} {a b : Classes H}

theorem dense_test (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (ha : a ∈ S) (hb : b ∈ S) (hda : S ⊆ closure (classOrbit k a))
    (hdb : S ⊆ closure (classOrbit k b))
    {T : Set (Coordinates H)} (ht : DefinedOver k T) (h : code a ∈ T) :
    code b ∈ T := by
  let V := S ∩ code ⁻¹' T
  have hV : Constructible V := hc.inter (constructible_code_test ht.constructible)
  have hm : classOrbit k a ⊆ V := by
    intro c hv
    exact ⟨hs.conjugates_subset ha hv,by
      obtain ⟨σ,hσ,rfl⟩ := hv
      rw [Set.mem_preimage,code_twist]
      exact ht.stable σ hσ _ h⟩
  obtain ⟨_,⟨_,hz⟩,σ,hσ,rfl⟩ := hV.meets_dense hi Set.inter_subset_left
    (hda.trans (closure_mono hm)) (hs.conjugates_subset hb) hdb
  rw [Set.mem_preimage,code_twist] at hz
  have he := ht.stable σ.symm hσ.symm _ hz
  rwa [show σ.symm ∘ σ ∘ code b = code b from funext fun i ↦ σ.symm_apply_apply _] at he

theorem dense_unique (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (ha : a ∈ S) (hb : b ∈ S) (hda : S ⊆ closure (classOrbit k a))
    (hdb : S ⊆ closure (classOrbit k b)) :
    classOrbit k a = classOrbit k b := by
  rw [← (Set.image_injective.mpr code_injective).eq_iff,code_classOrbit,code_classOrbit,
    conjugates_eq_iff,conjugate_iff_sameRelations]
  exact fun p ↦ ⟨dense_test hs hc hi ha hb hda hdb (.eqn p),
    dense_test hs hc hi hb ha hdb hda (.eqn p)⟩

theorem generic_unique (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (ha : a ∈ S) (hb : b ∈ S)
    (hda : natDim (tableMax k a) = lawDim (laws S))
    (hdb : natDim (tableMax k b) = lawDim (laws S)) :
    classOrbit k a = classOrbit k b :=
  dense_unique hs hc hi ha hb ((hs.dense_iff hi ha).mpr hda) ((hs.dense_iff hi hb).mpr hdb)

end FiniteHilbert.Parameters
