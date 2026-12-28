import FiniteHilbert.RootHits
import FiniteHilbert.RootMatchTest

/-!
# Recovering the images of the frame from the normalized coordinates
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [Field K] [DecidableEq K]

variable (ι : K →+* ℂ) {u v : Fin d → K} {i j l : Fin d}

include ι in
theorem coordinate_injective {a b c : K} (h : Triple a b c) :
    Function.Injective (coordinate a b c) := by
  intro t s he
  rw [coordinate_eq h h,← cross_map ι,cross_injective ((triple_map _ _ _ _).mpr h)] at he
  exact ι.injective he

include ι in
theorem frame_image {x y z : K} (hu : Triple (u i) (u j) (u l)) (ht : Triple x y z)
    (he : ∀ r, markers u (atThree u i j l) r = markers v (x,y,z) r) :
    atThree v i j l = (x,y,z) := by
  have hc := coordinate_injective ι ht
  refine Prod.ext (hc ((he i).symm.trans ?_))
    (Prod.ext (hc ((he j).symm.trans ?_)) (hc ((he l).symm.trans ?_))) <;>
      apply (coordinate_eq hu ht).mpr <;> simp [Cross,num]
  ring

theorem markers_iff {x y z : K} (hu : Triple (u i) (u j) (u l)) (ht : Triple x y z) :
    (∀ r, markers u (atThree u i j l) r = markers v (x,y,z) r) ↔
    ι ∘ v ∈ images (ι ∘ u) ∧ atThree v i j l = (x,y,z) := by
  constructor
  · intro he
    have e := frame_image ι hu ht he
    refine ⟨?_,e⟩
    obtain ⟨rfl,rfl,rfl⟩ : v i = x ∧ v j = y ∧ v l = z := by simpa [atThree] using e
    apply images_of_cross ((triple_map ι _ _ _).mpr hu) ((triple_map ι _ _ _).mpr ht)
    exact fun r ↦ (cross_map ι _ _ _ _ _ _ _ _).mpr ((coordinate_eq hu ht).mp (he r))
  rintro ⟨h,e⟩ r
  obtain ⟨rfl,rfl,rfl⟩ : v i = x ∧ v j = y ∧ v l = z := by simpa [atThree] using e
  exact (coordinate_eq hu ht).mpr
    ((cross_map ι _ _ _ _ _ _ _ _).mp (cross_of_images h i j l r))

end FiniteHilbert.BinaryForms
