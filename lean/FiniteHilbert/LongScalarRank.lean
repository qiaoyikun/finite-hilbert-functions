import FiniteHilbert.LongScalarControls

/-! The infinitesimal equations factor through two linear parts and the short pure tail. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.ScalarTail FiniteHilbert.Variation
namespace FiniteHilbert.LongScalar

variable {e d m p q : ℕ} (B : Frame e d m) (c : Coeff)
variable (hd : 2 ≤ d) (he : d ≤ e)

include hd he

theorem kill_above (hp : d-1 ≤ p+q) (v : Vec m)
    (hs : ∀ i, xp i + yp i = 1 → B.coord i v = 0)
    (hl : ∀ i, q = 0 → yp i = 0 → p+xp i ≤ e → B.coord i v = 0) :
    law B c (W B c p q) v = 0 := by
  rw [← B.sum_repr v,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi := pos i
  by_cases hc : B.coord i v = 0
  · rw [Basis.coord_apply] at hc
    rw [hc,zero_smul,map_zero]
  have hh := mt (hs i) hc
  rw [map_smul,← W_basis B c i,ScalarTail.mul B c hd he (by omega) hi]
  by_cases hq : 0 < q + yp i
  · rw [W_stop B c hq (by omega),smul_zero]
  have ht := mt (hl i (by omega) (by omega)) hc
  rw [W_high B c he (by omega),smul_zero]

theorem controls_ker : ker (controls B hd he) ≤ ker (relations B c) := by
  intro u hu
  obtain ⟨hx,hy⟩ := controls_zero B hd he (mem_ker.mp hu)
  apply mem_ker.mpr
  ext1 i
  let j := i.val+1
  have hj : 0 < j := Nat.succ_pos _
  have hj' : j ≤ d := i.isLt
  change error B c j u = 0
  rw [error,sub_apply,smul_apply,rate,rate,vary_two _ _ _ (by omega),vary_two _ _ _ (by omega)]
  have ha := kill_above B c hd he (p := d-j-1) (q := j) (by omega)
    _ hx (fun _ h ↦ by omega)
  have hb := kill_above B c hd he (p := d-j) (q := j-1) (by omega)
    _ (fun i hi ↦ hy i (.inl hi)) (fun i _ hq hp ↦ hy i (.inr ⟨hq,by omega⟩))
  have hc := kill_above B c hd he (p := e-1) (q := 0) (by omega)
    _ hx (fun i _ hq hp ↦ hx i (by have := pos i; omega))
  simp only [ha,hb,hc,smul_zero,add_zero,Nat.cast_zero,zero_smul,sub_zero]

theorem rank_controls : finrank ℂ (range (relations B c)) ≤ e-d+1+3 := by
  apply (rank_le_of_ker _ _ (controls_ker B c hd he)).trans
  apply (Submodule.finrank_le _).trans
  simp [Vec,finrank_prod,Nat.add_comm]

end FiniteHilbert.LongScalar
