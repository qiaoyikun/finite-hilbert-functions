import FiniteHilbert.StringBounds

/-!
# The long two-string bound

For x^b y = 0 and y² = xy modulo the (e-b+1)-st radical power,
multiplication by x takes the mixed end error to x^b times the square
error. After solving the square equation only the last pure power can
still contribute to the mixed error.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.TwoStrings

variable {e b d : ℕ} (B : Frame e b d) {L : Rule}

theorem last_power_bound (L : Rule) :
    finrank ℂ (cut B b b ⊓ ker (law B L (P B 0)) : Submodule ℂ (Vec d)) ≤ 1 := by
  let f := law B L (P B 0)
  let W := cut B b b
  have hi : cut B (b+1) b ≤ W.map f := by
    apply cut_le B L
    · intro i hi _
      refine ⟨P B (i-1),P_cut B (by omega : b ≤ i-1),?_⟩
      rw [show f = law B L (P B 0) from rfl,pp,zero_add,Nat.sub_add_cancel (by omega : 1 ≤ i)]
    intro i hi hi'
    omega
  have hk : ker (f.domRestrict W) = (W ⊓ ker f : Submodule ℂ (Vec d)).submoduleOf W := by
    ext v
    exact ⟨fun hv ↦ ⟨v.property,hv⟩,fun hv ↦ hv.2⟩
  have hu := (f.domRestrict W).finrank_range_add_finrank_ker
  have hm := Submodule.finrank_mono hi
  have hl : W ⊓ ker f ≤ W := inf_le_left
  rw [range_domRestrict,hk,(Submodule.submoduleOfEquivOfLe hl).finrank_eq,
    show finrank ℂ W = e-b+(b-b) from cut_rank B _ _] at hu
  rw [cut_rank] at hm
  change finrank ℂ ↥(W ⊓ ker f : Submodule ℂ (Vec d)) ≤ 1
  omega

theorem shift_DY (h : Valid e b L) (ht : L.tip = 0) (u : Images d)
    {i j : ℕ} (hi : i+j = b) :
    law B L (P B i) (DY B L j u) = law B L (P B b) u.2 := by
  induction j generalizing i with
  | zero => rw [DY_zero,show i = b by omega]
  | succ j ih =>
    rw [DY_succ,map_add,← assoc B L h,py B L h,Y_stop B ht (by omega),map_zero,
      zero_apply,zero_add,← assoc B L h,pp,add_zero]
    exact ih (by omega)

theorem shift_high (h : Valid e b L) (ht : L.tip = 0) (hb : 0 < b)
    {v : Vec d} (hv : v ∈ powerFromOne (law B L) (e-b)) :
    law B L (P B (b-1)) v = 0 := by
  rw [← mem_ker,shift_kernel B h ht (by omega : b ≤ b-1+1),Nat.sub_add_cancel hb]
  rw [power_cut B h] at hv
  refine (cut_le B L (p := e-b) (q := e-b) ?_ ?_) hv
  · exact fun _ hi _ ↦ P_cut B hi
  · exact fun _ _ _ ↦ Y_cut B ht (Nat.zero_le _)

/-- On the open stratum the differentiated relations are dependent
after multiplying the square equation by x^b. -/
theorem shift_square (h : Valid e b L) (ht : L.tip = 0) (hb : 2 ≤ b)
    (hy : law B L (Y B L 0) (Y B L 0) - Y B L 1 ∈ powerFromOne (law B L) (e-b))
    (u : Images d) :
    law B L (P B (b-1)) (squareError B L u) = law B L (P B 0) (DY B L b u) := by
  have hz := shift_high B h ht (by omega)
    (show extend B L u _ ∈ _ from extend_mem B h u (e-b) hy)
  rw [map_sub,map_sub,extend_Y B L u (show 1 < b by omega),sub_eq_zero] at hz
  have hv : law B L (P B (b-1)) (law B L (Y B L 0) u.2) = 0 := by
    rw [← assoc B L h,py B L h,Y_stop B ht (by omega),map_zero,zero_apply]
  rw [square_apply B (by omega),map_sub,map_sub,hv,sub_zero,sub_zero,hz,
    shift_DY B h ht u (show b-1+1 = b by omega),shift_DY B h ht u (zero_add b)]

theorem equations_tail_upper (h : Valid e b L) (ht : L.tip = 0) (hb : 2 ≤ b) (he : b ≤ e)
    (hy : law B L (Y B L 0) (Y B L 0) - Y B L 1 ∈ powerFromOne (law B L) (e-b)) :
    finrank ℂ (range (equations B L)) ≤ (e-1)+(b-1)+1 := by
  apply (rank_by_stages (equations B L) (squareError B L) (DY B L b) ?_).trans
  · apply Nat.add_le_add (square_bound B h)
    refine le_trans (Submodule.finrank_mono ?_) (last_power_bound B L)
    rintro _ ⟨u,hu,rfl⟩
    constructor
    · rw [← power_cut B h]
      exact (rates_mem B h u b).2
    · apply mem_ker.mpr
      rw [← shift_square B h ht hb hy,mem_ker.mp hu,map_zero]
  intro u hu
  rw [equations_iff,Y_stop B ht le_rfl,map_zero]
  have hp := (rates_mem B h u e).1
  rw [power_cut B h,cut_empty B le_rfl he,Submodule.mem_bot] at hp
  exact ⟨mem_ker.mp hu.1,hp,mem_ker.mp hu.2⟩

end FiniteHilbert.TwoStrings
