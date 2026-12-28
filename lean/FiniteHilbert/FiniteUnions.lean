import FiniteHilbert.Correspondence

/-!
# Finite unions of orbits in either geometric model

Only the union being studied must have finitely many classes. The
ambient locus can have positive modality.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF} {S : Set (Classes H)}

theorem closure_finite (hs : S.Finite) :
    closure (classOf ⁻¹' S) = classOf ⁻¹' (lowerClosure S : Set (Classes H)) := by
  have hu : classOf ⁻¹' S = ⋃ a ∈ S, fiber a := by
    ext K
    simp [fiber]
  rw [hu,hs.closure_biUnion]
  ext K
  simp only [Set.mem_iUnion₂,mem_orbit_closure,Set.mem_preimage,exists_prop]
  exact (mem_lowerClosure (s := S) (x := classOf K)).symm

theorem law_closure_finite (hs : S.Finite) :
    X H ∩ lawClosure (laws S) = laws (lowerClosure S) := by
  rw [← closure_toLaws,closure_finite hs,toLaws,
    Set.image_preimage_eq _ (classOf_surjective H)]

theorem closed_iff_lower (hs : S.Finite) :
    IsClosed (classOf ⁻¹' S) ↔ IsLowerSet S := by
  constructor
  · intro h b a hab hb
    have he := (classOf_surjective H).preimage_injective
      ((closure_finite hs).symm.trans h.closure_eq)
    exact he ▸ (show a ∈ (lowerClosure S : Set (Classes H)) from
      mem_lowerClosure.mpr ⟨b,hb,hab⟩)
  intro h
  exact isClosed_of_closure_subset (by rw [closure_finite hs,h.lowerClosure])

theorem law_closed_iff_lower (hs : S.Finite) :
    X H ∩ lawClosure (laws S) = laws S ↔ IsLowerSet S := by
  rw [law_closure_finite hs]
  constructor
  · intro h b a hab hb
    have hx := (mem_laws (lowerClosure S) (rep a)).mpr (by
      rw [ofLaw_rep]
      exact mem_lowerClosure.mpr ⟨b,hb,hab⟩)
    rwa [h,mem_laws,ofLaw_rep] at hx
  exact fun h ↦ congrArg laws h.lowerClosure

/-- A finite union is irreducible exactly when one orbit is dense in it. -/
theorem prime_iff_greatest (hs : S.Finite) :
    (equations (laws S)).IsPrime ↔ ∃ a, IsGreatest S a := by
  constructor
  · intro hp
    let I := fun a : Classes H ↦ equations (orbit a)
    have ht : hs.toFinset.inf I ≤ equations (laws S) := by
      intro p h
      apply mem_equations.mpr
      intro b hb
      obtain ⟨a,ha,hb⟩ := Set.mem_iUnion₂.mp hb
      exact mem_equations.mp ((Finset.inf_le (f := I) (hs.mem_toFinset.mpr ha)) h) b hb
    obtain ⟨a,ha,h⟩ := hp.inf_le'.mp ht
    refine ⟨a,hs.mem_toFinset.mp ha,?_⟩
    intro b hb
    exact (le_iff_equations _ _).mpr (h.trans
      (equations_anti (Set.subset_iUnion₂_of_subset b hb Set.Subset.rfl)))
  rintro ⟨a,ha,h⟩
  have he : equations (laws S) = equations (orbit a) := by
    apply le_antisymm (equations_anti (Set.subset_iUnion₂_of_subset a ha Set.Subset.rfl))
    apply subset_lawClosure_iff.mp
    intro b hb
    obtain ⟨c,hc,hb⟩ := Set.mem_iUnion₂.mp hb
    exact orbit_closure_invariant ((le_iff _ _).mp (h hc)) hb
  rw [he]
  exact orbit_prime _

theorem irreducible_iff_greatest (hs : S.Finite) :
    IsIrreducible (classOf ⁻¹' S) ↔ ∃ a, IsGreatest S a :=
  (irreducible_iff S).trans (prime_iff_greatest hs)


/-- A relative intersection is a single orbit closure precisely when
the two classes have the stated greatest lower bound. -/
theorem intersection_iff (x y z : Classes H) :
    (closure (fiber x) ∩ closure (fiber y) = closure (fiber z)) ↔
      ∀ w, w ≤ x ∧ w ≤ y ↔ w ≤ z := by
  constructor
  · intro h w
    obtain ⟨K,rfl⟩ := classOf_surjective H w
    rw [← mem_orbit_closure, ← mem_orbit_closure, ← mem_orbit_closure, ← h]
    rfl
  intro h
  ext K
  rw [Set.mem_inter_iff,mem_orbit_closure,mem_orbit_closure,mem_orbit_closure,h]

theorem law_intersection_iff (x y z : Classes H) :
    (orbitClosure x ∩ orbitClosure y = orbitClosure z) ↔
      ∀ w, w ≤ x ∧ w ≤ y ↔ w ≤ z := by
  constructor
  · intro h w
    rw [← ofLaw_rep w, ← relative_closure_iff, ← relative_closure_iff,
      ← relative_closure_iff, ← h]
    rfl
  intro h
  ext b
  by_cases hb : b ∈ X H
  · let v : Locus H := ⟨b,hb⟩
    change v.val ∈ _ ↔ v.val ∈ _
    rw [Set.mem_inter_iff,relative_closure_iff,relative_closure_iff,relative_closure_iff,h]
  simp [orbitClosure,hb]

theorem union_eq {x y : Classes H} (h : ∀ a, a ≤ x ∨ a ≤ y) :
    closure (fiber x) ∪ closure (fiber y) = Set.univ := by
  exact Set.eq_univ_of_forall fun K ↦ by
    rw [Set.mem_union,mem_orbit_closure,mem_orbit_closure]
    exact h _

theorem law_union_eq {x y : Classes H} (h : ∀ a, a ≤ x ∨ a ≤ y) :
    orbitClosure x ∪ orbitClosure y = X H := by
  refine Set.Subset.antisymm (Set.union_subset Set.inter_subset_left Set.inter_subset_left) ?_
  intro b hb
  let v : Locus H := ⟨b,hb⟩
  change v.val ∈ _
  rw [Set.mem_union,relative_closure_iff,relative_closure_iff]
  exact h _

end FiniteHilbert.Presentation
