import FiniteHilbert.StringLeibniz
import FiniteHilbert.LinearRanks

/-!
# Bounds from the three differentiated relations

The square relation takes values in the radical square. When the two
strings differ by at most one and the mixed string is the longer one,
the end relations contribute at most their length difference.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert

namespace TwoStrings
variable {e b d : ℕ} (B : Frame e b d) {L : Rule}

theorem rates_mem (h : Valid e b L) (u : Images d) (i : ℕ) :
    DP B L i u ∈ powerFromOne (law B L) i ∧ DY B L i u ∈ powerFromOne (law B L) i := by
  induction i with
  | zero => exact ⟨Submodule.mem_top,Submodule.mem_top⟩
  | succ i ih =>
    rw [DP_succ,DY_succ,comm B L (P B i) u.1,comm B L (Y B L i) u.1]
    obtain ⟨hp,hy⟩ := reach B L h i i le_rfl
    exact ⟨Submodule.add_mem _ (law_mul_mem _ hp) (law_mul_mem _ ih.1),
      Submodule.add_mem _ (law_mul_mem _ hy) (law_mul_mem _ ih.2)⟩

theorem extend_mem (h : Valid e b L) (u : Images d) (i : ℕ) :
    powerFromOne (law B L) i ≤ (powerFromOne (law B L) i).comap (extend B L u) := by
  have hn := antitone_nat_of_succ_le (powerFromOne_succ_le (law B L))
  rw [power_cut B h i]
  apply cut_le B L
  · intro j hj hj'
    rw [Submodule.mem_comap,extend_P _ _ _ hj',← power_cut B h]
    exact hn hj (rates_mem B h u j).1
  · intro j hj hj'
    rw [Submodule.mem_comap,extend_Y _ _ _ hj',← power_cut B h]
    exact hn hj (rates_mem B h u j).2

theorem square_bound (h : Valid e b L) :
    finrank ℂ (range (squareError B L)) ≤ (e-1)+(b-1) := by
  rw [← cut_rank B,← power_cut B h]
  apply Submodule.finrank_mono
  rintro _ ⟨u,rfl⟩
  change leibniz (law B L) (extend B L u) _ _ ∈ _
  rw [leibniz_apply]
  apply Submodule.sub_mem
  · apply Submodule.sub_mem
    · exact extend_mem B h u 1 (law_mul_mem _ Submodule.mem_top)
    · exact law_mul_mem _ Submodule.mem_top
  · exact law_mul_mem _ Submodule.mem_top

theorem cut_empty {i : ℕ} (he : e ≤ i) (hb : b ≤ i) : cut B i i = ⊥ := by
  rw [← Submodule.finrank_eq_zero,cut_rank]; omega

theorem equations_short (h : Valid e b L) (he : e ≤ b) :
    finrank ℂ (range (equations B L)) ≤ (e-1)+(b-1)+(b-e) := by
  apply (rank_by_stages (equations B L) (squareError B L) (DP B L e) ?_).trans
  · apply Nat.add_le_add (square_bound B h)
    have hi : (ker (squareError B L)).map (DP B L e) ≤ cut B e e := by
      rintro _ ⟨u,_,rfl⟩
      rw [← power_cut B h]
      exact (rates_mem B h u e).1
    simpa only [cut_rank,Nat.sub_self,zero_add] using Submodule.finrank_mono hi
  intro u hu
  rw [equations_iff,Y_end B L le_rfl,P_zero B he,smul_zero,map_zero]
  have hm := (rates_mem B h u b).2
  rw [power_cut B h,cut_empty B he le_rfl,Submodule.mem_bot] at hm
  exact ⟨mem_ker.mp hu.1,mem_ker.mp hu.2,hm⟩

theorem square_apply (hb : 0 < b) (u : Images d) :
    squareError B L u = extend B L u (law B L (Y B L 0) (Y B L 0)) -
      law B L (Y B L 0) u.2 - law B L (Y B L 0) u.2 := by
  change leibniz (law B L) (extend B L u) _ _ = _
  rw [leibniz_apply,extend_Y _ _ _ hb,DY_zero,comm B L u.2]

/-- For a square-zero second generator, varying its image sees the whole
mixed string after its first term. -/
theorem equations_square_zero (h : Valid e b L) (hb : 0 < b)
    (hy : law B L (Y B L 0) (Y B L 0) = 0) :
    b-1 ≤ finrank ℂ (range (equations B L)) := by
  have hi : cut B e 1 ≤ range (squareError B L) := by
    apply cut_le B L
    · intro i hi hi'; omega
    intro i hi _
    refine ⟨(0,(-1/2 : ℂ) • P B (i-1)),?_⟩
    simp only [square_apply B hb,hy,map_zero,map_smul,yp B L h,zero_add,
      Nat.sub_add_cancel hi]
    module
  have hr := Submodule.finrank_mono hi
  rw [cut_rank,Nat.sub_self,zero_add] at hr
  exact hr.trans (rank_le_of_ker _ _ (by rw [equations,ker_prod]; exact inf_le_left))

theorem DY_right (h : Valid e b L) (v : Vec d) (i : ℕ) :
    DY B L (i+1) (0,v) = law B L (P B i) v := by
  induction i with
  | zero => simp only [DY_succ,DY_zero,map_zero,zero_add]
  | succ i ih =>
    simp only [DY_succ B L _ (i+1),map_zero,zero_add,ih,← assoc B L h,pp]

/-- When the tip vanishes, differentiating the end of the mixed string
sees every pure power of degree greater than b. -/
theorem equations_tail_lower (h : Valid e b L) (ht : L.tip = 0) (hb : 0 < b) :
    e-b ≤ finrank ℂ (range (equations B L)) := by
  have hi : cut B b b ≤ range (mixedError B L) := by
    apply cut_le B L
    · intro i hi _
      refine ⟨(0,P B (i-b)),?_⟩
      rw [mixedError,sub_apply,flip_apply,Y_stop B ht le_rfl,map_zero,sub_zero,
        show DY B L b = DY B L (b-1+1) by rw [Nat.sub_add_cancel hb],
        DY_right B h,pp,show b-1+(i-b)+1 = i by omega]
    intro i hi hi'; omega
  have hr := Submodule.finrank_mono hi
  rw [cut_rank,Nat.sub_self,add_zero] at hr
  exact hr.trans (rank_le_of_ker _ _ (by
    rw [equations,ker_prod,ker_prod]
    exact inf_le_of_right_le inf_le_right))

end TwoStrings
end FiniteHilbert
