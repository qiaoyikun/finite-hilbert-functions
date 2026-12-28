import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Shifted subsets of a triangular array

A shifted set of quadratic monomials is an upper set of pairs
(i,j) with i ≤ j < n. In n+1 variables, the entry (0,n) forces
a full last column if present and an empty first row if absent.
-/

namespace FiniteHilbert.Monomial.Quadratic

open Finset

structure Upper (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop where
  bounds : ∀ {i j}, (i,j) ∈ S → i ≤ j ∧ j < n
  up : ∀ {i j k l}, (i,j) ∈ S → i ≤ k → j ≤ l → k ≤ l → l < n → (k,l) ∈ S

abbrev Shapes (n : ℕ) := {S : Finset (ℕ × ℕ) // Upper n S}

variable {n i j : ℕ}

theorem finite_shapes (n : ℕ) : Finite (Shapes n) := by
  apply Set.finite_coe_iff.mpr
  apply ((range n ×ˢ range n).powerset.finite_toSet).subset
  intro S hS
  apply mem_powerset.mpr
  rintro ⟨i,j⟩ h
  have h' := Upper.bounds hS h
  exact mem_product.mpr ⟨mem_range.mpr (h'.1.trans_lt h'.2),mem_range.mpr h'.2⟩

noncomputable instance shapesFintype (n : ℕ) : Fintype (Shapes n) :=
  @Fintype.ofFinite _ (finite_shapes n)

def bump (p : ℕ × ℕ) : ℕ × ℕ := (p.1+1,p.2+1)

theorem bump_injective : Function.Injective bump := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [bump]

def shift (S : Shapes n) : Shapes (n+1) := by
  refine ⟨S.val.image bump,?_,?_⟩
  · intro i j h
    obtain ⟨⟨k,l⟩,hk,he⟩ := mem_image.mp h
    have := S.property.bounds hk
    simp only [bump,Prod.mk.injEq] at he
    omega
  intro i j k l h hi hj hkl hl
  obtain ⟨⟨a,b⟩,ha,he⟩ := mem_image.mp h
  simp only [bump,Prod.mk.injEq] at he
  exact mem_image.mpr ⟨(k-1,l-1),S.property.up ha (by omega) (by omega) (by omega)
    (by omega),Prod.ext (show k-1+1 = k by omega) (show l-1+1 = l by omega)⟩

theorem shift_not_mem (S : Shapes n) : (0,n) ∉ (shift S).val := by
  intro h
  obtain ⟨⟨a,b⟩,_,he⟩ := mem_image.mp h
  simp [bump] at he

theorem card_shift (S : Shapes n) : (shift S).val.card = S.val.card :=
  card_image_of_injective _ bump_injective

def column (n : ℕ) : Finset (ℕ × ℕ) := (range (n+1)).image fun i ↦ (i,n)

theorem mem_column : (i,j) ∈ column n ↔ i ≤ n ∧ j = n := by
  simp [column,Nat.lt_succ_iff,eq_comm (a := n)]

def extend (S : Shapes n) : Shapes (n+1) := by
  refine ⟨S.val ∪ column n,?_,?_⟩
  · intro i j h
    rcases mem_union.mp h with h|h
    · have := S.property.bounds h
      omega
    have := mem_column.mp h
    omega
  intro i j k l h hi hj hkl hl
  apply mem_union.mpr
  by_cases he : l = n
  · exact .inr (mem_column.mpr ⟨by omega,he⟩)
  rcases mem_union.mp h with h|h
  · exact .inl (S.property.up h hi hj hkl (by omega))
  have := mem_column.mp h
  omega

theorem extend_mem (S : Shapes n) : (0,n) ∈ (extend S).val :=
  mem_union_right _ (mem_column.mpr ⟨Nat.zero_le n,rfl⟩)

theorem mem_extend (S : Shapes n) (hj : j < n) :
    (i,j) ∈ (extend S).val ↔ (i,j) ∈ S.val := by
  rw [extend,mem_union,mem_column]
  simp [hj.ne]

theorem card_extend (S : Shapes n) : (extend S).val.card = S.val.card + (n+1) := by
  have hd : Disjoint S.val (column n) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h h'
    exact (S.property.bounds h).2.ne (mem_column.mp h').2
  rw [extend,card_union_of_disjoint hd,column,
    card_image_of_injective _ (fun _ _ he ↦ (Prod.mk.inj he).1),card_range]

theorem shift_injective : Function.Injective (shift (n := n)) :=
  fun _ _ h ↦ Subtype.ext (image_injective bump_injective (congrArg Subtype.val h))

theorem extend_injective : Function.Injective (extend (n := n)) := by
  have sub (S T : Shapes n) (h : extend S = extend T) : S.val ⊆ T.val := by
    rintro ⟨i,j⟩ hs
    have hj := (S.property.bounds hs).2
    exact (mem_extend T hj).mp (h ▸ (mem_extend S hj).mpr hs)
  exact fun S T h ↦ Subtype.ext (Subset.antisymm (sub S T h) (sub T S h.symm))

theorem shift_ne_extend (S T : Shapes n) : shift S ≠ extend T :=
  fun h ↦ shift_not_mem S (h.symm ▸ extend_mem T)

theorem of_empty_row (T : Shapes (n+1)) (h : (0,n) ∉ T.val) :
    ∃ S, shift S = T := by
  let S := (range n ×ˢ range n).filter fun p ↦ bump p ∈ T.val
  have hs {i j : ℕ} : (i,j) ∈ S ↔ (i+1,j+1) ∈ T.val := by
    refine ⟨fun h ↦ (mem_filter.mp h).2,fun ht ↦ mem_filter.mpr ⟨?_,ht⟩⟩
    have := T.property.bounds ht
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have hS : Upper n S := by
    constructor
    · intro i j hi
      have := T.property.bounds (hs.mp hi)
      omega
    intro i j k l hi h₁ h₂ h₃ h₄
    exact hs.mpr (T.property.up (hs.mp hi) (by omega) (by omega) (by omega) (by omega))
  refine ⟨⟨S,hS⟩,Subtype.ext ?_⟩
  change S.image bump = T.val
  ext ⟨i,j⟩
  constructor
  · intro hi
    obtain ⟨⟨a,b⟩,ha,hb⟩ := mem_image.mp hi
    exact hb ▸ (mem_filter.mp ha).2
  intro hi
  have := T.property.bounds hi
  have hn : i ≠ 0 := fun he ↦ h (T.property.up hi he.le (by omega) (Nat.zero_le n) (Nat.lt_succ_self n))
  have he : bump (i-1,j-1) = (i,j) := Prod.ext
    (show i-1+1 = i by omega) (show j-1+1 = j by omega)
  apply mem_image.mpr
  refine ⟨(i-1,j-1),hs.mpr ?_,he⟩
  exact show bump (i-1,j-1) ∈ T.val from he.symm ▸ hi

theorem of_full_column (T : Shapes (n+1)) (h : (0,n) ∈ T.val) :
    ∃ S, extend S = T := by
  let S := T.val.filter fun p ↦ p.2 < n
  have hS : Upper n S := by
    constructor
    · intro i j h
      obtain ⟨hi,hj⟩ := mem_filter.mp h
      exact ⟨(T.property.bounds hi).1,hj⟩
    intro i j k l hi h₁ h₂ h₃ h₄
    exact mem_filter.mpr ⟨T.property.up (mem_filter.mp hi).1 h₁ h₂ h₃ (by omega),h₄⟩
  refine ⟨⟨S,hS⟩,Subtype.ext ?_⟩
  change S ∪ column n = T.val
  ext ⟨i,j⟩
  rw [mem_union,mem_column,show (i,j) ∈ S ↔ _ from mem_filter]
  constructor
  · rintro (⟨hi,_⟩|⟨hi,rfl⟩)
    · exact hi
    exact T.property.up h (Nat.zero_le _) le_rfl hi (Nat.lt_succ_self _)
  intro hi
  have := T.property.bounds hi
  by_cases hj : j = n
  · exact .inr ⟨by omega,hj⟩
  exact .inl ⟨hi,show j < n by omega⟩

noncomputable def split (n : ℕ) : Shapes n ⊕ Shapes n ≃ Shapes (n+1) :=
  Equiv.ofBijective (Sum.elim shift extend) (by
    constructor
    · rintro (S|S) (T|T) h
      · exact congrArg Sum.inl (shift_injective h)
      · exact (shift_ne_extend S T h).elim
      · exact (shift_ne_extend T S h.symm).elim
      · exact congrArg Sum.inr (extend_injective h)
    intro T
    by_cases ht : (0,n) ∈ T.val
    · obtain ⟨S,hs⟩ := of_full_column T ht
      exact ⟨.inr S,hs⟩
    obtain ⟨S,hs⟩ := of_empty_row T ht
    exact ⟨.inl S,hs⟩)

end FiniteHilbert.Monomial.Quadratic
