import FiniteHilbert.OrderSymmetry
import FiniteHilbert.SmallOrder

/-!
# Two order invariants for a finite table

Weight a point by the size of its principal filter. Record the
total weight of its principal filter and its principal ideal.
Both numbers are invariant under order automorphisms.
-/

namespace FiniteHilbert.Symmetry
open SmallOrder

variable {n j : ℕ} (D : SmallOrder n)

def Rel (i l : Fin n) : Prop := i = l ∨ i ∈ D.below l

instance (i l : Fin n) : Decidable (Rel D i l) := by unfold Rel; infer_instance

def weight (i : Fin n) : ℕ := ∑ x : Fin n, if Rel D i x then 1 else 0

def scoreWith (w : Fin n → ℕ) (i : Fin n) : ℕ × ℕ :=
  (∑ x : Fin n, if Rel D i x then w x else 0,
   ∑ x : Fin n, if Rel D x i then w x else 0)

def score := scoreWith D (weight D)

def perm (e : D.Vertex ≃o D.Vertex) : Equiv.Perm (Fin n) :=
  D.enum.trans (e.toEquiv.trans D.enum.symm)

variable {D} (e : D.Vertex ≃o D.Vertex)

theorem perm_rel (i l : Fin n) : Rel D (perm D e i) (perm D e l) ↔ Rel D i l :=
  show e (D.enum i) ≤ e (D.enum l) ↔ D.enum i ≤ D.enum l from e.le_iff_le

theorem weight_perm (i : Fin n) : weight D (perm D e i) = weight D i := by
  symm
  unfold weight
  exact Fintype.sum_equiv (perm D e) _ _ (fun x ↦ by simp only [perm_rel])

theorem score_perm (i : Fin n) : score D (perm D e i) = score D i := by
  symm
  unfold score scoreWith
  apply Prod.ext <;> dsimp only <;> apply Fintype.sum_equiv (perm D e) <;>
    intro x <;> simp only [perm_rel, weight_perm]

theorem score_rigid (h : ∀ i l, score D i = score D l → i = l) :
    Rigid D.Vertex := by
  intro f x
  exact D.enum.symm.injective (h _ _ (score_perm f x.idx))

end FiniteHilbert.Symmetry
