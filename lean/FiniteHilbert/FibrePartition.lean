import FiniteHilbert.GenericFibre

/-!
# Degree sum for one independent fibre

Choose one representative per top orbit inside the fibre. The number
of classes in the whole fibre is the sum of the relative degrees of
their fields of moduli.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} {m : ℕ} {k : Subfield ℂ} {u : Fin m → ℂ}
  {f : Classes H → Fin m → ℂ}

private def partition (S : Set (Classes H)) (O : Set (Set (Classes H)))
    (he : O = classOrbit k '' S) :
    (Σ o : O, ↥(o.val ∩ S)) ≃ S := by
  let g : (Σ o : O, ↥(o.val ∩ S)) → S := fun s ↦ ⟨s.2.val,s.2.property.2⟩
  have unique (o : O) (a : Classes H) (ha : a ∈ o.val) : o.val = classOrbit k a := by
    have h := he.le o.property
    obtain ⟨b,_,hb⟩ := h
    rw [← hb] at ha ⊢
    exact classOrbit_eq_iff.mpr ha
  apply Equiv.ofBijective g
  constructor
  · rintro ⟨o,x⟩ ⟨p,y⟩ h
    have hxy : x.val = y.val := congrArg Subtype.val h
    have hop : o = p := Subtype.ext ((unique _ _ x.property.1).trans
      ((congrArg (classOrbit k) hxy).trans (unique _ _ y.property.1).symm))
    subst p
    exact congrArg (Sigma.mk o) (Subtype.ext hxy)
  intro a
  have ho : classOrbit k a.val ∈ O := he.symm ▸ Set.mem_image_of_mem _ a.property
  exact ⟨⟨⟨_,ho⟩,a.val,classOrbit_eq_iff.mp rfl,a.property⟩,rfl⟩

theorem RespectsTwists.degree_sum (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (hu : AlgebraicIndependent k u) :
    letI := (h.generic_finite hf hu).1.fintype
    ∃ g : orbitsAt k H m → Classes H,
      (∀ o, f (g o) = u ∧ classOrbit k (g o) = o.val) ∧
      {a | f a = u}.ncard = ∑ o,
        Module.finrank (valueField k f (g o)) (moduliExtension (valueField k f (g o)) (g o)) := by
  letI := (h.generic_finite hf hu).1.fintype
  have he := h.top_orbits hf hu
  let T := {a | f a = u}
  let O := orbitsAt k H m
  have ho (o : O) : ∃ a ∈ T, classOrbit k a = o.val := by
    exact he.le o.property
  choose g hg hO using ho
  letI (o : O) : Finite ↥(o.val ∩ T) := ((hf u).subset Set.inter_subset_right).to_subtype
  refine ⟨g,fun o ↦ ⟨hg o,hO o⟩,?_⟩
  change Nat.card T = _
  rw [← Nat.card_congr (partition T O he),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro o _
  change (o.val ∩ T).ncard = _
  have ht : T = {a | f a = f (g o)} := by rw [show f (g o) = u from hg o]
  rw [← hO o,ht,h.fibre_degree (hf _)]

end FiniteHilbert.Parameters
