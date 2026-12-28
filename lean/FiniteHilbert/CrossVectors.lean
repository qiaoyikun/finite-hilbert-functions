import FiniteHilbert.SparePoint
import FiniteHilbert.ShortOrthogonality

/-! A diagonal array of cross terms and a single common column in the cyclic model. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}
variable {t : Vec k} {d : ℂ}

theorem cross_vectors (hp : p.Monic) (hq : q.Monic) (h : u*q+v*p = 1)
    (hn : p.natDegree = q.natDegree + 2*k + 1) (ht : Function.Injective t) (hd : ∀ i, d ≠ t i) :
    ∃ (U V : Fin k → AdjoinRoot p) (Z : AdjoinRoot p),
      (∀ i j, productPair hp q (U i) (U j) = 0) ∧
      (∀ i x, productPair hp q (U i) (embedShort p u hq x) = 0) ∧
      (∀ i j, productPair hp q (U i) (V j) = if i = j then ray (t i) else 0) ∧
      (∀ i, productPair hp q (U i) Z = ray d) := by
  have hw : IsUnit (AdjoinRoot.mk p q) :=
    isUnit_of_mul_eq_one _ _ ((mul_comm ..).trans (unit_of_bezout h))
  obtain ⟨z,hz⟩ := evaluation_vectors hp hw
  let c (i : Fin k) := (node t i).eval d
  have hc (i) : c i ≠ 0 := node_nonzero ht hd i
  have he (i) : (node t i).natDegree + 1 < p.natDegree := by
    have := node_degree ht i
    omega
  refine ⟨fun i ↦ (c i)⁻¹ • AdjoinRoot.mk p (node t i),
    fun i ↦ c i • z (t i),z d,?_,?_,?_,?_⟩
  · intro i j
    rw [map_smul (productPair hp q),LinearMap.smul_apply,map_smul,
      short_isotropic hp hn (node_degree ht i) (node_degree ht j),smul_zero,smul_zero]
  · intro i x
    rw [map_smul,LinearMap.smul_apply,short_orthogonal hp hq h hn (node_degree ht i),smul_zero]
  · intro i j
    rw [map_smul (productPair hp q),LinearMap.smul_apply,map_smul,hz _ _ (he i),node_at ht]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl,if_pos rfl,one_smul,inv_smul_smul₀ (hc i)]
    rw [if_neg hij,if_neg hij,zero_smul,smul_zero,smul_zero]
  intro i
  rw [map_smul,LinearMap.smul_apply,hz _ _ (he i)]
  exact inv_smul_smul₀ (hc i) _

end FiniteHilbert.Segre.Compression
