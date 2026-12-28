import FiniteHilbert.MaximalStrata

/-!
# Open orbits in a boundary

An individual arrow represents a boundary component exactly when
its target orbit is open in the boundary. This applies to every drop
of one, without assuming that the source has finite outdegree.
-/

noncomputable section
open HilbertModality Topology
namespace FiniteHilbert

/-- A locally closed point in a space with finitely many components
is open precisely when it is the generic point of a component. -/
theorem open_point_iff {X : Type*} [TopologicalSpace X] {x : X}
    (hf : (irreducibleComponents X).Finite) (hl : IsLocallyClosed ({x} : Set X)) :
    IsOpen ({x} : Set X) ↔ closure {x} ∈ irreducibleComponents X := by
  constructor
  · intro ho
    refine ⟨isIrreducible_singleton.closure,?_⟩
    intro U hU hi y hy
    rw [mem_closure_iff]
    intro V hv hy'
    obtain ⟨z,_,hz,hz'⟩ := hU.2 _ _ hv ho ⟨y,hy,hy'⟩ ⟨x,hi (subset_closure rfl),rfl⟩
    exact ⟨z,hz,hz'⟩
  intro hc
  obtain ⟨A,B,ha,hb,hx⟩ := hl
  let F := irreducibleComponents X \ {closure {x}}
  have hf' : F.Finite := hf.diff
  have h : IsClosed (⋃ V ∈ F, V) := hf'.isClosed_biUnion (fun V hV ↦
    isClosed_of_mem_irreducibleComponents _ hV.1)
  suffices {x} = A ∩ (⋃ V ∈ F, V)ᶜ by rw [this]; exact ha.inter h.isOpen_compl
  ext y
  constructor
  · intro hxy
    have e : y = x := hxy
    subst y
    have hx' : x ∈ A ∩ B := hx ▸ Set.mem_singleton x
    refine ⟨hx'.1,fun h ↦ ?_⟩
    obtain ⟨U,⟨hu,hn⟩,hy⟩ := Set.mem_iUnion₂.mp h
    have hi := closure_minimal (Set.singleton_subset_iff.mpr hy)
      (isClosed_of_mem_irreducibleComponents U hu)
    exact hn (Set.Subset.antisymm (hc.2 hu.1 hi) hi)
  rintro ⟨hy,h⟩
  have he : irreducibleComponent y = closure {x} := by
    by_contra hn
    exact h (Set.mem_iUnion₂.mpr ⟨_,⟨irreducibleComponent_mem_irreducibleComponents y,hn⟩,
      mem_irreducibleComponent⟩)
  rw [hx]
  exact ⟨hy,closure_minimal (hx.symm ▸ Set.inter_subset_right) hb (he ▸ mem_irreducibleComponent)⟩

namespace Moduli

variable {H : HF} {S : Set (Classes H)}

theorem open_class_iff (a : S) :
    IsOpen ({a} : Set S) ↔ Set.Iic a ∈ irreducibleComponents S := by
  rw [← relative_closure]
  apply open_point_iff (components_finite S)
  have he : ({a} : Set S) = Subtype.val ⁻¹' {a.val} := by
    ext b
    exact Subtype.ext_iff
  rw [he]
  exact (locallyClosed a.val).preimage continuous_subtype_val

theorem open_classes_finite (S : Set (Classes H)) :
    {a : S | IsOpen ({a} : Set S)}.Finite := by
  letI := (components_finite S).to_subtype
  let f : {a : S // IsOpen ({a} : Set S)} → ↥(irreducibleComponents S) :=
    fun a ↦ ⟨Set.Iic a.val,(open_class_iff a.val).mp a.property⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f
    (fun _ _ h ↦ Subtype.ext (Set.Iic_injective (congrArg Subtype.val h))))

theorem irreducible_iff_prime (S : Set (Classes H)) :
    IsIrreducible S ↔ (equations (Presentation.laws S)).IsPrime := by
  rw [← irreducible_preimage (quotient_laws H) (open_laws H) law_fiber,
    LawSpace.irreducible,LawSpace.val_image]

theorem open_of_full_dim (a : S) (hd : lawDim (Presentation.laws S) ≤ lawDim (orbit a.val)) :
    IsOpen ({a} : Set S) := by
  refine (open_class_iff a).mpr ⟨relative_irreducible a,?_⟩
  intro U hu hi
  let T := Subtype.val '' U
  have hp : (equations (Presentation.laws T)).IsPrime :=
    (irreducible_iff_prime T).mp (hu.image _ continuous_subtype_val.continuousOn)
  have ha : a.val ∈ T := Set.mem_image_of_mem _ (hi (le_refl a))
  have he : Presentation.laws T ⊆ lawClosure (orbit a.val) := by
    by_contra hn
    have hs : T ⊆ S := Subtype.coe_image_subset _ _
    exact (lawDim_lt_of_prime hp ((orbit_in_laws ha).trans (subset_lawClosure _)) hn).not_ge
      ((lawDim_mono (laws_mono hs)).trans hd)
  intro b hb
  obtain ⟨c,hc⟩ := LawSpace.surjective H b.val
  show b.val ≤ a.val
  rw [← Set.mem_Iic,← closure_singleton,← hc,mem_closure,Presentation.laws_singleton]
  apply he
  apply (Presentation.mem_laws _ c.locus).mpr
  show c.classOf ∈ T
  rw [hc]
  exact Set.mem_image_of_mem _ hb


theorem open_drop_one {a : Classes H} (b : Set.Iio a)
    (hd : orbitDimension a = orbitDimension b.val + 1) :
    IsOpen ({b} : Set (Set.Iio a)) := by
  apply open_of_full_dim
  obtain ⟨n,hn⟩ := lawDim_eq_nat (show (Presentation.laws (Set.Iio a)).Nonempty from
    ⟨_,orbit_in_laws b.property (lawOrbit_refl (rep b.val).val)⟩)
  rw [hn,orbitDimension_spec,natDim_le_natDim]
  have h := (law_boundary_dim a).not_ge
  rw [hn,orbitDimension_spec,hd,natDim_le_natDim] at h
  omega

theorem boundary_components_of_open {a : Classes H} (b : Set.Iio a)
    (ho : IsOpen ({b} : Set (Set.Iio a))) :
    Arrow a b.val ∧
    {z : lawBoundary a | z.val.classOf ≤ b.val} ∈ irreducibleComponents (lawBoundary a) ∧
    {z : idealBoundary a | Presentation.classOf z.val ≤ b.val} ∈
      irreducibleComponents (idealBoundary a) := by
  have hc := (open_class_iff b).mp ho
  exact ⟨(max_target b).mp (relative_max b hc),
    ((lawSubsetComponents _).symm ⟨_,hc⟩).property,
    ((idealSubsetComponents _).symm ⟨_,hc⟩).property⟩

/-- A codimension-one target represents a component in both models
even if the source also has infinitely many other targets. -/
theorem drop_one_both {a b : Classes H} (h : b ≤ a)
    (hd : orbitDimension a = orbitDimension b + 1) :
    Arrow a b ∧
    {z : lawBoundary a | z.val.classOf ≤ b} ∈ irreducibleComponents (lawBoundary a) ∧
    {z : idealBoundary a | Presentation.classOf z.val ≤ b} ∈
      irreducibleComponents (idealBoundary a) :=
  boundary_components_of_open (⟨b,(arrow_of_drop h hd).1⟩ : Set.Iio a) (open_drop_one _ hd)

theorem all_open_iff (S : Set (Classes H)) :
    (∀ a : S, IsMax a → IsOpen ({a} : Set S)) ↔ Finite {a : S // IsMax a} := by
  constructor
  · intro h
    exact Set.finite_coe_iff.mpr ((open_classes_finite S).subset (fun _ ha ↦ h _ ha))
  intro hf a ha
  exact (open_class_iff a).mpr ((relative_component_iff a).mpr ha)

/-- One immediate target which fails to have open orbit in the
boundary forces continuum many immediate targets. -/
theorem targets_iff_nonopen (a : Classes H) :
    Nonempty (Targets a ≃ ℂ) ↔
      ∃ b : Set.Iio a, Arrow a b.val ∧ ¬ IsOpen ({b} : Set (Set.Iio a)) := by
  rw [targets_iff_no_dense]
  have h := (all_open_iff (Set.Iio a)).trans (finite_maxima_iff _)
  simpa only [max_target,not_forall,not_exists,exists_prop,ne_eq] using (not_congr h).symm

end Moduli
end FiniteHilbert
