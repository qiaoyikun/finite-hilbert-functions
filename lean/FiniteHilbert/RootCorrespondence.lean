import FiniteHilbert.RootMarkers

/-!
# Projective identifications counted without labelling repeated factors

An identification records the image of each entry. The condition on the
bag means exactly that the target multiset, with multiplicities, is used.
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [Field K] [DecidableEq K]
variable (ι : K →+* ℂ) {u v : Fin d → K} {i j l : Fin d}

def identifications (u v : Fin d → K) : Set (Fin d → K) :=
  {w | ι ∘ w ∈ images (ι ∘ u) ∧ bag w = bag v}

theorem mem_hits (hu : Triple (u i) (u j) (u l)) (v : Fin d → K) (q) :
    q ∈ hits u v (atThree u i j l) ↔
    ∃ w ∈ identifications ι u v, atThree w i j l = q := by
  obtain ⟨x,y,z⟩ := q
  rw [hits,Finset.mem_filter,mem_frames,bag_eq]
  constructor
  · rintro ⟨⟨ht,_⟩,σ,hσ⟩
    obtain ⟨h,e⟩ := (markers_iff ι (v := v ∘ σ) hu ht).mp hσ
    exact ⟨v ∘ σ,⟨h,bag_perm v σ⟩,e⟩
  rintro ⟨w,⟨hw,hb⟩,he⟩
  obtain ⟨σ,hσ⟩ := bag_eq.mp hb
  obtain ⟨rfl,rfl,rfl⟩ : w i = x ∧ w j = y ∧ w l = z := by simpa [atThree] using he
  have ht := (triple_map ι (w i) (w j) (w l)).mp
    ((images.blocks hw).triple (i := i) (j := j) (k := l) ((triple_map ι _ _ _).mpr hu))
  have hh (r) : w r ∈ points v := mem_points.mpr ⟨_,(hσ r).symm⟩
  refine ⟨⟨ht,hh _,hh _,hh _⟩,σ,fun r ↦ ?_⟩
  have he' := (markers_iff ι (v := w) hu ht).mpr ⟨hw,rfl⟩ r
  exact he'.trans (congrArg (coordinate _ _ _) (hσ r))

theorem hits_bij (hu : Triple (u i) (u j) (u l)) (v : Fin d → K) :
    Set.BijOn (fun w ↦ atThree w i j l) (identifications ι u v)
      ↑(hits u v (atThree u i j l)) := by
  refine ⟨fun w hw ↦ (mem_hits ι hu v _).mpr ⟨w,hw,rfl⟩,?_,
    fun q hq ↦ (mem_hits ι hu v q).mp hq⟩
  intro w hw w' hw' he
  obtain ⟨hi,hj,hl⟩ : w i = w' i ∧ w j = w' j ∧ w l = w' l := by
    simpa [atThree] using he
  have ht := (images.blocks hw.1).triple (i := i) (j := j) (k := l)
    ((triple_map ι _ _ _).mpr hu)
  have ha := images.trans (images.inverse hw.1) hw'.1
  have hh := images.fixed ha ht (congrArg ι hi.symm) (congrArg ι hj.symm) (congrArg ι hl.symm)
  exact funext fun r ↦ ι.injective (congrFun hh r)

theorem hits_card {p} (hp : p ∈ frames (points u)) (v : Fin d → K) :
    (identifications ι u v).Finite ∧
      Nat.card (identifications ι u v) = (hits u v p).card := by
  obtain ⟨i,j,l,rfl⟩ := indices hp
  have hb := hits_bij ι ((at_mem _ _ _ _).mp hp) v
  exact ⟨hb.finite_iff_finite.mpr (Finset.finite_toSet _),
    (Nat.card_congr (Set.BijOn.equiv _ hb)).trans (by simp)⟩

theorem hits_nonempty {p} (hp : p ∈ frames (points u)) (v : Fin d → K) :
    (hits u v p).Nonempty ↔
    ∃ σ : Equiv.Perm (Fin d), (ι ∘ v) ∘ σ ∈ images (ι ∘ u) := by
  obtain ⟨i,j,l,rfl⟩ := indices hp
  have ht := (at_mem _ _ _ _).mp hp
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨w,⟨hw,hb⟩,_⟩ := (mem_hits ι ht v q).mp hq
    obtain ⟨σ,hs⟩ := bag_eq.mp hb
    rw [show w = v ∘ σ from funext hs] at hw
    exact ⟨σ,hw⟩
  rintro ⟨σ,hσ⟩
  exact ⟨_,(mem_hits ι ht v _).mpr ⟨v ∘ σ,⟨hσ,bag_perm _ _⟩,rfl⟩⟩

end FiniteHilbert.BinaryForms
