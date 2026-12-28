import FiniteHilbert.EvaluationVectors
import Mathlib.LinearAlgebra.Lagrange

/-! Normalize the Lagrange columns using one additional node. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}
variable {t : Vec k} {d : ℂ}

def node (t : Vec k) (i : Fin k) := Lagrange.basis Finset.univ t i

theorem node_degree (ht : Function.Injective t) (i : Fin k) :
    (node t i).natDegree < k := by
  rw [node,Lagrange.natDegree_basis ht.injOn (Finset.mem_univ i),Finset.card_univ,
    Fintype.card_fin]
  have := i.isLt
  omega

theorem node_at (ht : Function.Injective t) (i j : Fin k) :
    (node t i).eval (t j) = if i = j then 1 else 0 := by
  split
  · subst j
    exact Lagrange.eval_basis_self ht.injOn (Finset.mem_univ i)
  next h => exact Lagrange.eval_basis_of_ne h (Finset.mem_univ j)

theorem node_nonzero (ht : Function.Injective t) (hd : ∀ i, d ≠ t i) (i : Fin k) :
    (node t i).eval d ≠ 0 := by
  rw [node,Lagrange.eval_basis_not_at_node (Finset.mem_univ i) (hd i)]
  exact mul_ne_zero (Lagrange.eval_nodal_not_at_node fun j _ ↦ hd j)
    (mul_ne_zero (Lagrange.nodalWeight_ne_zero ht.injOn (Finset.mem_univ i))
      (inv_ne_zero (sub_ne_zero.mpr (hd i))))

end FiniteHilbert.Segre.Compression
