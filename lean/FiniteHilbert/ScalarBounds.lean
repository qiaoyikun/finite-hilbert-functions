import FiniteHilbert.ScalarRelations

/-! Uniform bounds for the dimension of every binary scalar-tail table. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.ScalarTail
open Variation

variable {e d m p q : ℕ} (B : Frame e d m) (c : Coeff)
variable (hd : 2 ≤ d) (he : d ≤ e)
include hd he

theorem last_product (hq : 0 < q) (hl : d-1 ≤ p+q) (v : Vec m) :
    law B c (W B c p q) v ∈ powerFromOne (law B c) (e-1) := by
  apply basis_image B (law B c (W B c p q)) _ v
  intro i
  have hi := pos i
  rw [← W_basis B c i,mul B c hd he (by omega) hi]
  by_cases h : p+xp i+(q+yp i) = d
  · rw [W_edge B c (by omega) h]
    apply Submodule.smul_mem
    rw [← W_zero B c]
    exact reach B c hd he (by omega)
  rw [W_stop B c (by omega) (by omega)]
  exact Submodule.zero_mem _

theorem error_first (u : Images 2 m) (hq : q ≤ d) :
    error B c q u ∈ powerFromOne (law B c) (d-1) := by
  rw [error,sub_apply,smul_apply]
  exact Submodule.sub_mem _
    ((chart B c hd he).filtration u (m := ![d-q,q]) (by rw [degree_two]; omega)).2
    (Submodule.smul_mem _ _ ((chart B c hd he).filtration u
      (m := ![e,0]) (by rw [degree_two]; omega)).2)

theorem error_rest (u : Images 2 m) (hq : 2 ≤ q) (hq' : q ≤ d) :
    error B c q u ∈ powerFromOne (law B c) (e-1) := by
  rw [error,sub_apply,smul_apply,rate,vary_two _ _ _ (by omega)]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
  · exact last_product B c hd he (by omega) (by omega) _
  · exact last_product B c hd he (by omega) (by omega) _
  · exact ((chart B c hd he).filtration u (m := ![e,0]) (by rw [degree_two]; omega)).2

theorem rank_upper : finrank ℂ (range (relations B c)) ≤ e := by
  let S := fun i : Fin d ↦ powerFromOne (law B c) (if i.val = 0 then d-1 else e-1)
  have hs (u : Images 2 m) (i : Fin d) : relations B c u i ∈ S i := by
    change error B c (i.val+1) u ∈ S i
    dsimp [S]
    split
    · exact error_first B c hd he u i.isLt
    · exact error_rest B c hd he u (by omega) i.isLt
  apply (rank_pi_bound _ S hs).trans
  have hr (i : Fin d) : finrank ℂ (S i) = 1 + if i.val = 0 then e-d else 0 := by
    let t := if i.val = 0 then d-1 else e-1
    have ht : d-1 ≤ t := by unfold t; split <;> omega
    refine (last_rank B c hd he t ht).trans ?_
    unfold t
    split <;> omega
  simp only [hr,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  let z : Fin d := ⟨0,by omega⟩
  have hz (i : Fin d) : i.val = 0 ↔ i = z := by rw [Fin.ext_iff]
  simp only [hz,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  omega

/-- Varying y by a pure power differentiates the first equation onto
the entire tail. The coefficient of x^e on the right may be arbitrary. -/
theorem rank_lower : e-d+1 ≤ finrank ℂ (range (relations B c)) := by
  have hl : powerFromOne (law B c) (d-1) ≤ range (error B c 1) := by
    rw [powers B c hd he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i|⟨j,i⟩,hi,rfl⟩
    · change d-1 ≤ i.val at hi
      let n := i.val+1-(d-1)
      have hn : 0 < n := by dsimp [n]; omega
      have hh : d-1+n = i.val+1 := by dsimp [n]; omega
      refine ⟨![0,P B n],?_⟩
      rw [error,sub_apply,smul_apply,rate,rate,vary_two _ _ _ (by omega),vary_two _ _ _ (by omega)]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,smul_zero,Nat.cast_zero,
        zero_smul,zero_add,Nat.cast_one,one_smul,sub_zero,Nat.sub_self,W_zero]
      rw [pp B c hd he (by omega) hn,hh,P_basis]
    change d-1 ≤ j.val at hi
    omega
  have hr := Submodule.finrank_mono hl
  rw [last_rank B c hd he _ le_rfl,show e-(d-1) = e-d+1 by omega] at hr
  apply hr.trans
  refine rank_le_of_ker _ _ ?_
  intro u hu
  exact mem_ker.mpr (congrFun (mem_ker.mp hu) ⟨0,by omega⟩)

end FiniteHilbert.ScalarTail
