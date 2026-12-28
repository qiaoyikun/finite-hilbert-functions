import FiniteHilbert.RootCorrespondence

/-!
# The cases of at most two distinct points

Only the values assigned to the two blocks need to be tried.
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [DecidableEq K]

def assignments (u v : Fin d → K) : Finset (Fin d → K) :=
  let t := (points u ×ˢ points v ×ˢ points v).image fun (x,a,b) i ↦
    if u i = x then a else b
  (insert u t).filter fun w ↦ bag w = bag v ∧ ∀ i j, u i = u j ↔ w i = w j

theorem no_triple {u : Fin d → K} (h : (points u).card < 3) :
    ¬ ∃ i j l, Triple (u i) (u j) (u l) := by
  rintro ⟨i,j,l,ht⟩
  have hp (r) : u r ∈ points u := mem_points.mpr ⟨r,rfl⟩
  exact (not_le.mpr h)
    (Finset.two_lt_card_iff.mpr ⟨_,_,_,hp i,hp j,hp l,ht.1,ht.2.1,ht.2.2⟩)

theorem assignment_values {u w : Fin d → K} (h : (points u).card < 3)
    (hs : SameBlocks u w) (i : Fin d) :
    ∃ j, w = fun r ↦ if u r = u i then w i else w j := by
  by_cases hc : ∀ r, u r = u i
  · exact ⟨i,funext fun r ↦ by simp [(hs r i).mp (hc r)]⟩
  push_neg at hc
  obtain ⟨j,hj⟩ := hc
  refine ⟨j,funext fun r ↦ ?_⟩
  split
  · exact (hs r i).mp (by assumption)
  apply (hs r j).mp
  by_contra hn
  exact no_triple h ⟨i,j,r,hj.symm,Ne.symm (by assumption),Ne.symm hn⟩

variable [Field K]

theorem assignments_eq (ι : K →+* ℂ) {u v : Fin d → K} (h : (points u).card < 3) :
    (assignments u v : Set (Fin d → K)) = identifications ι u v := by
  ext w
  rw [Finset.mem_coe,assignments,Finset.mem_filter]
  constructor
  · rintro ⟨_,hb,hs⟩
    exact ⟨(mobius_of_few hs (no_triple h)).lift ι,hb⟩
  rintro ⟨hw,hb⟩
  have hs := ((lift_test ι _ _).mp hw).1
  refine ⟨?_,hb,hs⟩
  cases isEmpty_or_nonempty (Fin d) with
  | inl he => exact Finset.mem_insert.mpr (.inl (funext fun i ↦ isEmptyElim i))
  | inr he =>
    obtain ⟨i⟩ := he
    obtain ⟨j,hj⟩ := assignment_values h hs i
    obtain ⟨σ,hσ⟩ := bag_eq.mp hb
    have hp (r) : w r ∈ points v := mem_points.mpr ⟨_,(hσ r).symm⟩
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
      ⟨(u i,w i,w j),Finset.mem_product.mpr ⟨mem_points.mpr ⟨i,rfl⟩,
        Finset.mem_product.mpr ⟨hp i,hp j⟩⟩,hj.symm⟩))

end FiniteHilbert.BinaryForms
