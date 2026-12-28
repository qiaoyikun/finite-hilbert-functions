import FiniteHilbert.LengthGrowth

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


open Filter Asymptotics Topology

theorem cutoff_limit : Tendsto (fun l ↦ (cutoff l : ℝ) / l) atTop (𝓝 (1/4)) := by
  apply HilbertModality.Counts.slope
  apply IsBigO.trans _ one_log
  apply IsBigO.of_bound 1
  filter_upwards with l
  have h₁ : 4*(cutoff l : ℝ) ≤ l + 1 := by
    exact_mod_cast (show 4*cutoff l ≤ l+1 by unfold cutoff;omega)
  have h₂ : (l : ℝ) ≤ 4*cutoff l + 2 := by
    exact_mod_cast (show l ≤ 4*cutoff l+2 by unfold cutoff;omega)
  rw [norm_one,mul_one,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

theorem shifted_limit (c : ℝ) :
    Tendsto (fun l : ℕ ↦ ((l : ℝ) - c) / l) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_natCast_atTop_atTop.const_div_atTop c)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have he : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  rw [sub_div,div_self he]

theorem binomial_limit (n : ℕ) :
    Tendsto (fun l : ℕ ↦ ((l-n).choose 2 : ℝ) / (l : ℝ)^3) atTop (𝓝 0) := by
  have h := (((shifted_limit n).mul (shifted_limit (n+1))).div_const 2).div_atTop
    tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop n] with l hl
  rw [Nat.cast_choose_two,Nat.cast_sub hl]
  ring

theorem cubic_limit (a b : ℝ) :
    Tendsto (fun l : ℕ ↦ (cutoff l : ℝ) * (cutoff l+1) * (cutoff l+a) / b / (l : ℝ)^3)
      atTop (𝓝 (1/64/b)) := by
  have hc (t : ℝ) : Tendsto (fun l ↦ ((cutoff l : ℝ)+t)/l) atTop (𝓝 (1/4)) := by
    simpa only [add_zero,add_div] using cutoff_limit.add
      (tendsto_natCast_atTop_atTop.const_div_atTop t)
  have h := ((cutoff_limit.mul (hc 1)).mul (hc a)).div_const b
  rw [show (1:ℝ)/4*(1/4)*(1/4)=1/64 by norm_num] at h
  apply h.congr'
  filter_upwards with l
  ring

theorem error_limit {u : ℕ → ℝ} (h : u =O[atTop] (fun l ↦ (l : ℝ))) :
    Tendsto (fun l ↦ u l / (l : ℝ)^3) atTop (𝓝 0) := by
  have hl : (fun l : ℕ ↦ (l : ℝ)) =o[atTop] (fun l ↦ (l : ℝ)^3) := by
    apply (isLittleO_iff_tendsto (by simp)).mpr
    have hh := (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).div_atTop
      tendsto_natCast_atTop_atTop
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with l h₁
    have he : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    field_simp;ring
  exact (h.trans_isLittleO hl).tendsto_div_nhds_zero

theorem vertex_limit :
    Tendsto (fun l ↦ (vertices l : ℝ) / (l : ℝ)^3) atTop (𝓝 (1/384)) := by
  have h := ((error_limit vertex_estimate).add (cubic_limit 5 6)).add (binomial_limit 1)
  norm_num at h
  apply h.congr'
  filter_upwards with l
  simp only [vertexError,vertexMain,← add_div]
  ring

theorem cover_limit :
    Tendsto (fun l ↦ (covers l : ℝ) / (l : ℝ)^3) atTop (𝓝 (1/192)) := by
  have h := ((error_limit cover_estimate).add (cubic_limit 2 3)).add (binomial_limit 2)
  norm_num at h
  apply h.congr'
  filter_upwards with l
  simp only [coverError,coverMain,← add_div]
  ring

theorem mean_limit :
    Tendsto (fun l ↦ (vertices l : ℝ) / (num l * (l : ℝ)^2)) atTop (𝓝 (1/480)) := by
  have h := vertex_limit.div num_limit (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have he : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  simp only [Pi.div_apply]
  rw [div_div_div_comm,show (l : ℝ)^3/l = (l : ℝ)^2 by field_simp;ring,div_div]

end FiniteHilbert.Length
