import FiniteHilbert.WeightedPencil
import FiniteHilbert.ShortRepresentative

/-! Represent evaluation by a vector of the weighted product pairing. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}

def ray (t : ℂ) : Vec 2 := ![1,t]

def evaluation (t : ℂ) : Dual ℂ ℂ[X] where
  toFun a := a.eval t
  map_add' _ _ := eval_add
  map_smul' s a := eval_smul s a t

theorem evaluation_vectors (hp : p.Monic) (h : IsUnit (AdjoinRoot.mk p q)) :
    ∃ z : ℂ → AdjoinRoot p, ∀ (t : ℂ) (a : ℂ[X]), a.natDegree + 1 < p.natDegree →
      productPair hp q (AdjoinRoot.mk p a) (z t) = a.eval t • ray t := by
  letI := hp.finite_adjoinRoot
  have hs : Function.Surjective (weighted hp q) :=
    (injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      (weighted_injective hp h)
  choose z hz using fun t ↦ hs ((evaluation t).comp (short hp))
  have he (t : ℂ) (a : ℂ[X]) (ha : a.natDegree < p.natDegree) :
      weighted hp q (AdjoinRoot.mk p a) (z t) = a.eval t := by
    rw [weighted_symm,hz,LinearMap.comp_apply,short,AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hp).mpr (degree_lt_degree ha)]
    rfl
  refine ⟨z,fun t a ha ↦ ?_⟩
  rw [pair_eq,companionOp,times_mk,he t a (by omega),he t (Polynomial.X*a)
    (natDegree_mul_le.trans_lt (by rw [natDegree_X]; omega)),eval_mul,eval_X]
  funext i
  fin_cases i <;> simp [ray,mul_comm]

end FiniteHilbert.Segre.Compression
