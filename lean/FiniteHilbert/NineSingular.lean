import FiniteHilbert.SingularBoundary

/-! Two maximal singular classes, with exactly the same proper specializations. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

def nine : SmallOrder 9 where
  name := !["D", "O1", "O2", "O3", "O4", "O5", "O7", "O6", "O8"]
  below := ![[2,3,4,5,6,7,8], [2,3,4,5,6,7,8], [3,4,5,6,7,8], [5,7,8],
    [5,6,7,8], [7,8], [8], [8], []]
  children := ![[2], [2], [3,4], [5], [5,6], [7], [8], [8], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

def label : Fin 9 → Classes [1,4,2] := Fin.cons point old

theorem label_le (i j : Fin 9) :
    label i ≤ label j ↔ nine.enum i ≤ nine.enum j := by
  change label i ≤ label j ↔ i = j ∨ i ∈ nine.below j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact iff_of_true le_rfl (.inl rfl)
    | succ j =>
      have h : ∀ k : Fin 8, ¬(0 = k.succ ∨ 0 ∈ nine.below k.succ) := by decide
      simp only [label,Fin.cons_succ,Fin.cons_zero]
      exact iff_of_false (essential_not_le j) (h j)
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      have h : ∀ k : Fin 8, k ≠ 0 ↔ k.succ = 0 ∨ k.succ ∈ nine.below 0 := by decide
      simp only [label,Fin.cons_succ,Fin.cons_zero,below_iff]
      exact h i
    | succ j =>
      have h : ∀ k l : Fin 8, k = l ∨ k ∈ Fixed.pencils.below l ↔
          k.succ = l.succ ∨ k.succ ∈ nine.below l.succ := by decide
      simp only [label,Fin.cons_succ,old_le]
      exact h i j

def embed : nine.Vertex ↪o Classes [1,4,2] :=
  OrderEmbedding.ofMapLEIff (fun v ↦ label v.idx) fun i j ↦ label_le i.idx j.idx

theorem embed_range : Set.range embed = locus 4 := by
  ext a
  rw [singular_cases]
  constructor
  · rintro ⟨⟨i⟩,rfl⟩
    change label i = point ∨ ∃ j, label i = old j
    induction i using Fin.cases with
    | zero => exact Or.inl (Fin.cons_zero _ _)
    | succ i => exact Or.inr ⟨i,Fin.cons_succ _ _ _⟩
  rintro (rfl | ⟨i,rfl⟩)
  · exact ⟨nine.enum 0,show label 0 = point from Fin.cons_zero _ _⟩
  exact ⟨nine.enum i.succ,show label i.succ = old i from Fin.cons_succ _ _ _⟩

theorem embed_lower : IsLowerSet (Set.range embed) := by rw [embed_range]; exact lower _

end FiniteHilbert.SingularPencil.FourVariables
