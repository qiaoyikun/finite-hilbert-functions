import FiniteHilbert.FreshDepth

/-! Quantifying tuples of any finite index type costs their cardinality in depth. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {α β : Type*} {n m : ℕ}

theorem depth_alls (p : language.BoundedFormula α n) :
    depth p.alls = n + depth p := by
  induction n with
  | zero => rw [BoundedFormula.alls,zero_add]
  | succ n ih =>
    rw [BoundedFormula.alls,ih,depth]
    omega

theorem depth_relabel (f : α → β ⊕ Fin m) (p : language.BoundedFormula α n) :
    depth (p.relabel f) = depth p := by
  induction p with
  | falsum | equal | rel => rfl
  | imp p q hp hq =>
    change max (depth (p.relabel f)) (depth (q.relabel f)) = max (depth p) (depth q)
    rw [hp,hq]
  | all p ih =>
    unfold BoundedFormula.relabel at *
    simp only [BoundedFormula.mapTermRel,BoundedFormula.castLE_rfl,depth,ih]

theorem depth_iAlls [Finite β] (p : language.Formula (α ⊕ β)) :
    depth (Formula.iAlls β p) = Nat.card β + depth p := by
  unfold Formula.iAlls
  dsimp only
  rw [depth_alls,depth_relabel,add_zero]
  congr 1
  exact (Nat.card_congr (Classical.choice
    (Classical.choose_spec (Finite.exists_equiv_fin β)))).trans (Nat.card_fin _)
    |>.symm

theorem depth_iExs [Finite β] (p : language.Formula (α ⊕ β)) :
    depth (Formula.iExs β p) = Nat.card β + depth p := by
  unfold Formula.iExs
  dsimp only
  rw [depth_exs,depth_relabel,add_zero]
  congr 1
  exact (Nat.card_congr (Classical.choice
    (Classical.choose_spec (Finite.exists_equiv_fin β)))).trans (Nat.card_fin _)
    |>.symm

theorem depth_iInf_le {ι : Type*} [Finite ι] (p : ι → language.BoundedFormula α n)
    (h : ∀ i, depth (p i) ≤ m) : depth (BoundedFormula.iInf p) ≤ m := by
  letI := Fintype.ofFinite ι
  have hh (l : List ι) : depth ((l.map p).foldr (· ⊓ ·) ⊤) ≤ m := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons i l ih =>
      rw [List.map_cons,List.foldr_cons,depth_and]
      exact max_le (h i) ih
  exact hh Finset.univ.toList

end FiniteHilbert.Diagrams
