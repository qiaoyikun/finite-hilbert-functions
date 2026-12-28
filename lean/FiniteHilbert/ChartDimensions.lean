import FiniteHilbert.LawPatches
import FiniteHilbert.ConstructibleLocus

/-!
# Dimension comparison on an orbit stratum

The forward fiber is the entire orbit of the new law. Since the map
is injective on classes, each reverse fiber is contained in a single
orbit of the original action. Apply the companion's parameter bound.
-/

noncomputable section
open HilbertModality Fibers
namespace FiniteHilbert.Moduli

variable {H K : HF} {f : Classes H → Classes K} {S : Set (Classes H)}
  {j k c c' : ℕ}

theorem class_eq_of_common_coord {a b : Classes H} {y : LawIndex (radicalDim H) → ℂ}
    (ha : y ∈ lawCoordinates '' orbit a) (hb : y ∈ lawCoordinates '' orbit b) : a = b := by
  obtain ⟨z,hz,rfl⟩ := ha
  obtain ⟨w,hw,he⟩ := hb
  obtain rfl := lawCoordinates_injective he
  have h := (ofLaw_eq_iff (rep a) (rep b)).mpr (lawOrbit_trans hz (lawOrbit_symm hw))
  simpa only [ofLaw_rep] using h

theorem LawChart.reverse_bound (C : LawChart f) (hi : Function.Injective f)
    (hs : S ⊆ stratum H j) (y : LawIndex (radicalDim K) → ℂ) :
    affineDim (reverse C.relation (C.patch S) y) ≤ natDim j := by
  rcases Set.eq_empty_or_nonempty (reverse C.relation (C.patch S) y) with he|⟨x,hx,hy⟩
  · rw [he,affineDim_empty];exact bot_le
  obtain ⟨a,ha,_,hr⟩ := C.relation_eq hx
  rw [hr] at hy
  have he : lawDim (orbit a) = natDim j := (orbitDimension_spec a).trans (congrArg natDim (hs ha))
  rw [← he]
  apply affineDim_mono
  rintro z ⟨hz,hm⟩
  obtain ⟨b,_,hb,ht⟩ := C.relation_eq hz
  rw [ht] at hm
  exact hi (class_eq_of_common_coord hm hy) ▸ hb

theorem LawChart.compare (C : LawChart f) (hi : Function.Injective f)
    (hs : Constructible S) (hj : S ⊆ stratum H j) (hk : Set.MapsTo f S (stratum K k))
    {m : ℕ} (hm : natDim (m+j) ≤ affineDim (C.patch S)) :
    natDim (k+m) ≤ lawDim (Presentation.laws (f '' S)) := by
  apply parameter_bound C.relation_def (C.constructible hs) hm
  · intro x hx
    obtain ⟨a,ha,_,he⟩ := C.relation_eq hx
    rw [he]
    exact Set.image_mono (orbit_in_laws (Set.mem_image_of_mem f ha))
  · intro x hx
    obtain ⟨a,ha,_,he⟩ := C.relation_eq hx
    rw [he]
    exact (orbitDimension_spec (f a)).trans (congrArg natDim (hk ha))
  exact fun y _ ↦ C.reverse_bound hi hj y

theorem LocallyPolynomial.compare_constructible (hf : LocallyPolynomial f)
    (hi : Function.Injective f) (hshift : ∀ a, orbitDimension (f a) + c = orbitDimension a + c')
    (hs : Constructible S) (hne : S.Nonempty) :
    lawDim (Presentation.laws S) + natDim c' ≤ lawDim (Presentation.laws (f '' S)) + natDim c := by
  obtain ⟨C,j,hj⟩ := hf.full_patch hne
  obtain ⟨d,hd⟩ := lawDim_eq_nat (laws_nonempty hne)
  rw [hd] at hj ⊢
  obtain ⟨x,hx⟩ := nonempty_of_dim hj
  obtain ⟨a,⟨ha,haj⟩,_,_⟩ := C.relation_eq hx
  change orbitDimension a = j at haj
  have hjd : j ≤ d := by
    have h := lawDim_mono (orbit_in_laws ha)
    rw [orbitDimension_spec,haj,hd] at h
    exact natDim_le_natDim.mp h
  have ht : Set.MapsTo f (S ∩ stratum H j) (stratum K (orbitDimension (f a))) := by
    rintro b ⟨_,hb⟩
    change orbitDimension b = j at hb
    change orbitDimension (f b) = _
    have := hshift a
    have := hshift b
    omega
  have he := C.compare hi (hs.inter (constructible_stratum H j)) Set.inter_subset_right ht
    (m := d-j) (by rwa [Nat.sub_add_cancel hjd])
  have hu := he.trans (lawDim_mono (laws_mono (Set.image_mono Set.inter_subset_left)))
  have ha' := hshift a
  rw [← natDim_add,show d+c' = orbitDimension (f a)+(d-j)+c by omega,natDim_add]
  exact add_le_add hu le_rfl

theorem lawDim_closure_classes (S : Set (Classes H)) :
    lawDim (Presentation.laws (closure S)) = lawDim (Presentation.laws S) := by
  apply le_antisymm _ (lawDim_mono (laws_mono subset_closure))
  apply le_trans _ (lawDim_closure _).le
  apply lawDim_mono
  intro z hz
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
  exact (closure_at_orbit ho S).mp ha

/-- A uniform shift of orbit dimensions gives a one-sided shift for
the dimensions of arbitrary families of classes. -/
theorem LocallyPolynomial.compare (hf : LocallyPolynomial f) (hi : Function.Injective f)
    (hshift : ∀ a, orbitDimension (f a) + c = orbitDimension a + c')
    (S : Set (Classes H)) :
    lawDim (Presentation.laws S) + natDim c' ≤ lawDim (Presentation.laws (f '' S)) + natDim c := by
  rcases Set.eq_empty_or_nonempty S with rfl|hne
  · simp [lawDim,Presentation.laws]
  have hs := hf.compare_constructible hi hshift (constructible_closed isClosed_closure)
    (hne.mono subset_closure)
  rw [lawDim_closure_classes S] at hs
  have hm : Set.MapsTo f S (f '' S) := fun _ h ↦ Set.mem_image_of_mem f h
  have ht := lawDim_mono (laws_mono (hm.closure hf.continuous).image_subset)
  rw [lawDim_closure_classes] at ht
  exact hs.trans (add_le_add ht le_rfl)

theorem LocallyPolynomial.modality (hf : LocallyPolynomial f) (hi : Function.Injective f)
    (hshift : ∀ a, orbitDimension (f a) + c = orbitDimension a + c')
    {r : ℕ} (h : ModalityAtLeast H r) : ModalityAtLeast K r := by
  obtain ⟨j,⟨b,hb⟩,hd⟩ := h
  rw [← laws_stratum] at hb hd
  obtain ⟨a,ha,_⟩ := Set.mem_iUnion₂.mp hb
  change orbitDimension a = j at ha
  let k := orbitDimension (f a)
  have hk : k + c = j + c' := ha ▸ hshift a
  have ht : f '' stratum H j ⊆ stratum K k := by
    rintro _ ⟨x,hx,rfl⟩
    change orbitDimension x = j at hx
    change orbitDimension (f x) = k
    have := hshift x
    omega
  refine ⟨k,?_,?_⟩
  · rw [← laws_stratum]
    exact laws_nonempty ⟨f a,rfl⟩
  have hl := (add_le_add hd (le_refl (natDim c'))).trans
    ((hf.compare hi hshift (stratum H j)).trans
      (add_le_add (lawDim_mono (laws_mono ht)) le_rfl))
  rw [← natDim_add,show j+r+c' = k+r+c by omega,laws_stratum] at hl
  exact cancel_dim hl

end FiniteHilbert.Moduli
