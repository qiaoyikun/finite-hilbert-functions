import FiniteHilbert.SegreNormalize
import FiniteHilbert.SegrePartitions

/-! Classification by the pattern of equal eigenvalues in each partition. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {x y z w : ℂ} {L M : Blocks ℂ}

theorem three_blocks (x y z : ℂ) : Classified [(x,2),(y,1),(z,1)] := by
  by_cases h : x = y
  · subst y
    by_cases k : x = z
    · subst z
      exact class_11 x
    exact class_5 k
  by_cases k : x = z
  · subst z
    exact Classified.of_perm (.cons _ (.swap ..)) (class_5 h)
  by_cases l : y = z
  · subst z
    exact class_6 h
  exact class_0 h k l

theorem first_pair (x y z : ℂ) (hn : x ≠ y ∨ x ≠ z) :
    Classified [(x,1),(x,1),(y,1),(z,1)] := by
  by_cases h : x = y
  · subst y
    exact class_9 (hn.resolve_left (not_not.mpr rfl))
  by_cases k : x = z
  · subst z
    exact Classified.of_perm (.cons _ (.cons _ (.swap ..))) (class_9 h)
  by_cases l : y = z
  · subst z
    exact class_8 h
  exact class_3 h k l

def singles {n : ℕ} (u : Vec n) : Blocks ℂ := List.ofFn fun i ↦ (u i,1)

def Distinct (L : Blocks ℂ) : Prop :=
  ∃ u : Vec 4, Function.Injective u ∧ L = singles u

theorem four_blocks (h : Admissible [(x,1),(y,1),(z,1),(w,1)]) :
    Classified [(x,1),(y,1),(z,1),(w,1)] ∨ Distinct [(x,1),(y,1),(z,1),(w,1)] := by
  by_cases hxy : x = y
  · subst y
    left
    apply first_pair
    by_contra! he
    have ht := h.2 x
    rw [← he.1,← he.2] at ht
    simp at ht
  by_cases hxz : x = z
  · subst z
    exact Or.inl (Classified.of_perm (.cons _ (.swap ..)) (first_pair x y w (.inl hxy)))
  by_cases hxw : x = w
  · subst w
    exact Or.inl (Classified.of_perm
      (.cons _ (List.perm_middle (l₁ := [(y,1),(z,1)]) (l₂ := [])))
      (first_pair x y z (.inl hxy)))
  by_cases hyz : y = z
  · subst z
    exact Or.inl (Classified.of_perm
      (List.perm_middle (l₁ := [(y,1),(y,1)]) (l₂ := [(w,1)])).symm
      (first_pair y x w (.inl (Ne.symm hxy))))
  by_cases hyw : y = w
  · subst w
    exact Or.inl (Classified.of_perm ((List.Perm.cons _ (.cons _ (.swap ..))).trans
      (List.perm_middle (l₁ := [(y,1),(y,1)]) (l₂ := [(z,1)])).symm)
      (first_pair y x z (.inl (Ne.symm hxy))))
  by_cases hzw : z = w
  · subst w
    exact Or.inl (Classified.of_perm
      (List.perm_append_comm (l₁ := [(x,1),(y,1)]) (l₂ := [(z,1),(z,1)]))
      (first_pair z x y (.inl (Ne.symm hxz))))
  right
  refine ⟨![x,y,z,w],?_,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hxy,hxz,hxw,hyz,hyw,hzw,Ne.symm hxy,Ne.symm hxz,Ne.symm hxw,
      Ne.symm hyz,Ne.symm hyw,Ne.symm hzw]

theorem exhaustive (h : Admissible L) (hd : size L = 4) :
    Classified L ∨ Distinct L := by
  rcases size_four h.1 hd with ⟨x,rfl⟩|⟨x,y,p⟩|⟨x,y,rfl⟩|⟨x,y,z,p⟩|⟨x,y,z,w,rfl⟩
  · exact Or.inl (class_4 x)
  · left
    apply Classified.of_perm p
    by_cases he : x = y
    · subst y
      exact class_7 x
    exact class_1 he
  · left
    by_cases he : x = y
    · subst y
      exact class_10 x
    exact class_2 he
  · exact Or.inl (Classified.of_perm p (three_blocks x y z))
  exact four_blocks h

end FiniteHilbert.Segre.Four
