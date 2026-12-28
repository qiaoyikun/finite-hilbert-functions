import FiniteHilbert.ChangeKernelSlope

/-! Divide a relation at a missing node to contradict independence on the shorter list. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem RowRelation.support (h : RowRelation B t d ξ z) (ht : Function.Injective t)
    (hd : ∀ i, d ≠ t i) (hf : FreeRows B t) (j : Fin k) : ξ j ≠ 0 := by
  intro hj
  let c (i : Fin k) := (d-t j)/(t i-t j)
  let y := (∑ i, c i • ξ i) + z
  let η (i : Fin k) := (1-c i) • ξ i + if i = j then y else 0
  have he (i) : member (tensor B) (atSlope (t i)) (η i) = 0 := by
    simp only [η,map_add,map_smul,h.row,smul_zero,zero_add]
    by_cases hi : i = j
    · rw [if_pos hi,hi]
      exact h.fill ht hj
    rw [if_neg hi,map_zero]
  have hs : ∑ i, η i = (∑ i, ξ i) + z := by
    simp only [η,sub_smul,one_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,y]
    abel
  have hz := hf η he (by rw [hs,h.relation])
  have hn (i) : ξ i = 0 := by
    by_cases hi : i = j
    · exact hi.symm ▸ hj
    have hc : 1 - c i ≠ 0 := sub_ne_zero.mpr (Ne.symm fun e ↦ hd i
      (sub_left_inj.mp ((div_eq_one_iff_eq (sub_ne_zero.mpr (ht.ne hi))).mp e)))
    have h0 := hz i
    simp only [η,if_neg hi,add_zero] at h0
    exact (smul_eq_zero.mp h0).resolve_left hc
  apply h.nonzero
  simpa only [hz,hn,Finset.sum_const_zero,zero_add] using hs.symm

end FiniteHilbert.Segre.Compression
