import FiniteHilbert.MarkedDiagram
import FiniteHilbert.RootMatchTest
import FiniteHilbert.RootBag

/-! Exchange two marks with equal multiplicities on a support of size at most three. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Marked

open scoped Classical
variable {d : ℕ} {u v : Vec d} {i j k l : Fin d}

theorem same_point (he : u i = u j) : vector u i = vector u j := by
  rw [vector,vector,he]

theorem via_bag (h : v ∈ images u) (hb : bag v = bag u) (he : v i = u j) :
    vector u i = vector u j := by
  obtain ⟨σ,hσ⟩ := bag_eq.mp hb
  have hm : u ∘ σ ∈ images u := (show v = u ∘ σ from funext hσ) ▸ h
  exact (vector_match σ hm i).trans (same_point ((hσ i).symm.trans he))

theorem count_at (u : Vec d) (i : Fin d) : (bag u).count (u i) = mult u i := by
  rw [← card_fibre u,Fintype.card_subtype]
  rfl

theorem swap_bag (hm : mult u i = mult u j) :
    (bag u).map (Equiv.swap (u i) (u j)) = bag u := by
  let e := Equiv.swap (u i) (u j)
  apply Multiset.ext.mpr
  intro a
  obtain ⟨b,rfl⟩ := e.surjective a
  rw [Multiset.count_map_eq_count' e _ e.injective]
  by_cases h : b = u i
  · rw [h,Equiv.swap_apply_left,count_at,count_at,hm]
  by_cases h' : b = u j
  · rw [h',Equiv.swap_apply_right,count_at,count_at,hm]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem images_three (hs : SameBlocks u v) (hd : distinct u ≤ 3) :
    v ∈ images u := by
  by_cases h : ∃ i j k, Triple (u i) (u j) (u k)
  · obtain ⟨i,j,k,ht⟩ := h
    have he : {u i,u j,u k} = support u := by
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff,belongs]
      simpa [ht.1,ht.2.1,ht.2.2,distinct] using hd
    apply match_three hs ht
    intro l
    simpa using (he.symm ▸ belongs u l : u l ∈ ({u i,u j,u k} : Finset ℂ))
  exact (mobius_of_few hs h).lift (RingHom.id ℂ)

theorem transitive_three (hd : distinct u ≤ 3) (hm : mult u i = mult u j) :
    vector u i = vector u j := by
  let e := Equiv.swap (u i) (u j)
  have hs : SameBlocks u (e ∘ u) := fun _ _ ↦ e.injective.eq_iff.symm
  apply via_bag (images_three hs hd)
  · rw [bag,← Multiset.map_map]
    exact swap_bag hm
  exact Equiv.swap_apply_left _ _

end FiniteHilbert.BinaryForms.Marked
