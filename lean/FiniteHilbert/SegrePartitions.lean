import FiniteHilbert.SegreBlocks

/-! At size four there are only five possible partitions of the block lengths. -/
noncomputable section
namespace FiniteHilbert.Segre.Four

variable {K : Type*} {L : Blocks K}

theorem empty_of_zero (h : valid L) (hd : size L = 0) : L = [] := by
  rcases L with _ | ⟨⟨a,m⟩,L⟩
  · rfl
  rw [valid_cons] at h
  rw [size_cons] at hd
  omega

theorem split_positive (h : valid L) (hpos : 0 < size L) :
    ∃ (a : K) (m : ℕ) (M : Blocks K), L = (a,m)::M ∧ 0 < m ∧ valid M := by
  rcases L with _ | ⟨⟨a,m⟩,M⟩
  · exact False.elim (by simp at hpos)
  exact ⟨a,m,M,rfl,(valid_cons ..).mp h⟩

theorem size_one (h : valid L) (hd : size L = 1) : ∃ x : K, L = [(x,1)] := by
  obtain ⟨a,m,M,rfl,hm,hM⟩ := split_positive h (by omega)
  rw [size_cons] at hd
  exact ⟨a,by rw [empty_of_zero hM (by omega),show m = 1 by omega]⟩

theorem size_two (h : valid L) (hd : size L = 2) :
    (∃ x : K, L = [(x,2)]) ∨ ∃ x y : K, L = [(x,1),(y,1)] := by
  obtain ⟨a,m,M,rfl,hm,hM⟩ := split_positive h (by omega)
  rw [size_cons] at hd
  rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
  · obtain ⟨x,rfl⟩ := size_one hM (by omega)
    exact Or.inr ⟨_,_,rfl⟩
  exact Or.inl ⟨a,by rw [empty_of_zero hM (by omega)]⟩

theorem size_three (h : valid L) (hd : size L = 3) :
    (∃ x : K, L = [(x,3)]) ∨ (∃ x y : K, L.Perm [(x,2),(y,1)]) ∨
      ∃ x y z : K, L = [(x,1),(y,1),(z,1)] := by
  obtain ⟨a,m,M,rfl,hm,hM⟩ := split_positive h (by omega)
  rw [size_cons] at hd
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl
  · rcases size_two hM (by omega) with ⟨x,rfl⟩|⟨x,y,rfl⟩
    · exact Or.inr (.inl ⟨x,a,.swap ..⟩)
    exact Or.inr (.inr ⟨_,_,_,rfl⟩)
  · obtain ⟨x,rfl⟩ := size_one hM (by omega)
    exact Or.inr (.inl ⟨a,x,.refl _⟩)
  exact Or.inl ⟨a,by rw [empty_of_zero hM (by omega)]⟩

theorem size_four (h : valid L) (hd : size L = 4) :
    (∃ x : K, L = [(x,4)]) ∨ (∃ x y : K, L.Perm [(x,3),(y,1)]) ∨
    (∃ x y : K, L = [(x,2),(y,2)]) ∨ (∃ x y z : K, L.Perm [(x,2),(y,1),(z,1)]) ∨
    ∃ x y z w : K, L = [(x,1),(y,1),(z,1),(w,1)] := by
  obtain ⟨a,m,M,rfl,hm,hM⟩ := split_positive h (by omega)
  rw [size_cons] at hd
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl|rfl|rfl|rfl
  · rcases size_three hM (by omega) with ⟨x,rfl⟩|⟨x,y,p⟩|⟨x,y,z,rfl⟩
    · exact Or.inr (.inl ⟨x,a,.swap ..⟩)
    · exact Or.inr (.inr (.inr (.inl ⟨x,a,y,(p.cons _).trans (.swap ..)⟩)))
    exact Or.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl⟩)))
  · rcases size_two hM (by omega) with ⟨x,rfl⟩|⟨x,y,rfl⟩
    · exact Or.inr (.inr (.inl ⟨_,_,rfl⟩))
    exact Or.inr (.inr (.inr (.inl ⟨a,x,y,.refl _⟩)))
  · obtain ⟨x,rfl⟩ := size_one hM (by omega)
    exact Or.inr (.inl ⟨a,x,.refl _⟩)
  exact Or.inl ⟨a,by rw [empty_of_zero hM (by omega)]⟩

end FiniteHilbert.Segre.Four
