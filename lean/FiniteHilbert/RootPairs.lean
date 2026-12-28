import FiniteHilbert.RootCounts

/-!
# Two distinct points and the unordered pair of multiplicities
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

theorem two_of_pair {i j : Fin d} (hne : u i ≠ u j)
    (hc : ∀ k, u k = u i ∨ u k = u j) : distinct u = 2 := by
  rw [distinct,Finset.card_eq_two]
  refine ⟨u i,u j,hne,?_⟩
  ext x
  rw [mem_support,Finset.mem_insert,Finset.mem_singleton]
  exact ⟨fun ⟨k,hk⟩ ↦ hk ▸ hc k,by
    rintro (rfl|rfl)
    · exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩⟩

theorem pair_of_two (h : distinct u = 2) (i : Fin d) :
    ∃ j, u i ≠ u j ∧ ∀ k, u k = u i ∨ u k = u j := by
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp h
  have hm (k : Fin d) : u k = x ∨ u k = y := by
    simpa only [he,Finset.mem_insert,Finset.mem_singleton] using belongs u k
  rcases hm i with hi|hi
  · obtain ⟨j,hj⟩ := (mem_support (u := u) (x := y)).mp (by simp [he])
    exact ⟨j,by rw [hi,hj]; exact hxy,fun k ↦ by rw [hi,hj]; exact hm k⟩
  obtain ⟨j,hj⟩ := (mem_support (u := u) (x := x)).mp (by simp [he])
  exact ⟨j,by rw [hi,hj]; exact hxy.symm,fun k ↦ by rw [hi,hj]; exact (hm k).symm⟩

theorem mult_complement {i j : Fin d} (hne : u i ≠ u j)
    (hc : ∀ k, u k = u i ∨ u k = u j) : mult u j = d - mult u i := by
  have he : block u j = (block u i)ᶜ := by
    ext k
    rw [mem_block,Finset.mem_compl,mem_block]
    exact ⟨fun hj hi ↦ hne (hi.symm.trans hj),(hc k).resolve_left⟩
  rw [mult,he,Finset.card_compl,Fintype.card_fin]
  rfl

theorem pair_sizes (h : distinct u = 2) (i : Fin d) : sizes u = {minor u i} := by
  obtain ⟨j,hij,hc⟩ := pair_of_two h i
  have he : minor u j = minor u i := by
    have := mult_le u i
    unfold minor
    rw [mult_complement hij hc]
    omega
  have hm {a b} (ha : u a = u b) : minor u a = minor u b := by
    unfold minor mult block
    rw [ha]
  ext k
  rw [mem_sizes,Finset.mem_singleton]
  refine ⟨?_,fun hk ↦ ⟨i,hk.symm⟩⟩
  rintro ⟨a,rfl⟩
  exact (hc a).elim hm (fun ha ↦ (hm ha).trans he)

theorem match_minor (h : distinct v = 2) {i j : Fin d} (he : minor u i = minor v j) :
    ∃ k, mult u i = mult v k := by
  obtain ⟨k,hjk,hc⟩ := pair_of_two h j
  have hi := mult_le u i
  have hj := mult_le v j
  unfold minor at he
  by_cases e : mult u i = mult v j
  · exact ⟨j,e⟩
  exact ⟨k,by rw [mult_complement hjk hc]; omega⟩

end FiniteHilbert.BinaryForms
