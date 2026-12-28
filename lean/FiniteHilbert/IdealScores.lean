import FiniteHilbert.OrderScores

/-! The principal-ideal version of the finite rigidity criterion. -/
namespace FiniteHilbert.Symmetry

variable {n : ℕ} (D : SmallOrder n)

def idealWeight (i : Fin n) : ℕ := ∑ x : Fin n, if Rel D x i then 1 else 0

def idealScore := scoreWith D (idealWeight D)

variable {D} (e : D.Vertex ≃o D.Vertex)

theorem idealWeight_perm (i : Fin n) : idealWeight D (perm D e i) = idealWeight D i := by
  symm
  unfold idealWeight
  exact Fintype.sum_equiv (perm D e) _ _ (fun x ↦ by simp only [perm_rel])

theorem idealScore_perm (i : Fin n) : idealScore D (perm D e i) = idealScore D i := by
  symm
  unfold idealScore scoreWith
  apply Prod.ext <;> dsimp only <;> apply Fintype.sum_equiv (perm D e) <;>
    intro x <;> simp only [perm_rel, idealWeight_perm]

theorem idealScore_rigid (h : ∀ i j, idealScore D i = idealScore D j → i = j) :
    Rigid D.Vertex := by
  intro f x
  exact D.enum.symm.injective (h _ _ (idealScore_perm f x.idx))

end FiniteHilbert.Symmetry
