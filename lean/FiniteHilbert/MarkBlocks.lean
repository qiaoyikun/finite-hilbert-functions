import FiniteHilbert.MarkTuples

/-! Assign a multiplicity to each distinct root. The allowed weights may
be restricted arbitrarily, including to the empty set. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}
variable {P : ℕ → Prop} {c : Fin (d+1)}

def rootBlock (u : Vec d) (t : ℕ) (P : ℕ → Prop) (m : Fin (d+1)) : Finset ℂ :=
  if P m.val then level u t m.val else ∅

theorem mem_rootBlock : z ∈ rootBlock u t P c ↔ P c.val ∧ z ∈ level u t c.val := by
  by_cases h : P c.val <;> simp [rootBlock,h]

theorem rootBlock_subset (c : Fin (d+1)) : rootBlock u t P c ⊆ piece u t P := by
  intro z hz
  obtain ⟨hp,h⟩ := mem_rootBlock.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_level_iff.mp h
  exact mem_piece.mpr ⟨i,hi.symm ▸ hp,rfl⟩

theorem rootBlock_cover (hz : z ∈ piece u t P) : ∃ c, z ∈ rootBlock u t P c := by
  obtain ⟨i,hi,rfl⟩ := mem_piece.mp hz
  exact ⟨⟨mult u i,Nat.lt_succ_of_le (mult_le u i)⟩,mem_rootBlock.mpr
    ⟨hi,mem_level_iff.mpr ⟨i,rfl,rfl⟩⟩⟩

def rootWeight (z : ↥(piece u t P)) : Fin (d+1) :=
  (rootBlock_cover z.property).choose

theorem rootWeight_mem (z : ↥(piece u t P)) : z.val ∈ rootBlock u t P (rootWeight z) :=
  (rootBlock_cover z.property).choose_spec

theorem all_markedRoots (u : Vec d) (t : ℕ) (P : ℕ → Prop) :
    Subtype.val ∈ markedRoots u t (rootWeight (u := u) (t := t) (P := P)) :=
  ⟨Subtype.val_injective,fun z ↦ (mem_rootBlock.mp (rootWeight_mem z)).2⟩

theorem rootWeight_iff (ht : Separates u t) (z : ↥(piece u t P)) :
    rootWeight z = c ↔ z.val ∈ rootBlock u t P c := by
  refine ⟨fun e ↦ e ▸ rootWeight_mem z,fun h ↦ ?_⟩
  exact Fin.ext (level_unique ht (mem_rootBlock.mp (rootWeight_mem z)).2 (mem_rootBlock.mp h).2)

def rootWeightEquiv (ht : Separates u t) (P : ℕ → Prop) (c : Fin (d+1)) :
    {z : ↥(piece u t P) // rootWeight z = c} ≃ ↥(rootBlock u t P c) where
  toFun z := ⟨_,(rootWeight_iff ht z.val).mp z.property⟩
  invFun z := ⟨⟨_,rootBlock_subset c z.property⟩,(rootWeight_iff ht _).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem all_markedRoots_count (ht : Separates u t) (P : ℕ → Prop) :
    (markedRoots u t (rootWeight (u := u) (t := t) (P := P))).ncard =
      ∏ c, (rootBlock u t P c).card.factorial := by
  rw [markedRoots_card ht]
  apply Finset.prod_congr rfl
  intro c _
  rw [Nat.card_congr (rootWeightEquiv ht P c),Nat.card_eq_finsetCard]
  by_cases h : P c.val <;> simp [rootBlock,h,Nat.descFactorial_self]

end FiniteHilbert.Moments
