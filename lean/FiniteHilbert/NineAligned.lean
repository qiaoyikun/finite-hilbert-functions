import FiniteHilbert.NineVectors
import FiniteHilbert.NineTransform

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

variable {e m : ℕ} (B : BasisAt e m) (D : Data)
local notation "μ" => law B D

variable {x y z u v : Vec m} {f : Dual ℂ (Vec m)}

theorem active_side (hD : Valid D) (hp : D.p ≠ 0) :
    D.b = 0 ∧ D.d = 0 ∧ D.l = 0 := hD.2.resolve_left hp

theorem mod_J (he : 3 ≤ e) (hD : Valid D) (hp : D.p ≠ 0)
    (hf : ∀ v ∈ powerFromOne μ 2, f v = 0) (hv : v ∈ J B) (x : Vec m) :
    f (μ x v) = 0 := by
  obtain ⟨hb,hd,hl⟩ := active_side D hD hp
  obtain ⟨a,h,hh,rfl⟩ := decompose_J B D he hD hv
  obtain ⟨b,c,d,k,hk,rfl⟩ := decompose B D he hD x
  have hX : f (X B) = 0 := hf _ (reach _ _ (by omega))
  rw [omit_square' B D f hf hh,omit_square B D f hf hk]
  simp only [Z,Y,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,mul_side,
    P_side B D he (by decide : 0 < 1),mixed,first,if_true,prod,hb,hd,hl,zero_smul,
    zero_add,hX,smul_zero,map_zero,add_zero]

theorem zero_J (he : 3 ≤ e) (hD : Valid D) (hp : D.p ≠ 0) (hj : D.j = 0)
    (hu : u ∈ J B) (hv : v ∈ J B) : μ u v = 0 := by
  obtain ⟨_,_,hl⟩ := active_side D hD hp
  obtain ⟨a,h,hh,rfl⟩ := decompose_J B D he hD hu
  have h1 : μ h v = 0 := (second B D he hD hh).1 hv
  have hz : J B ≤ LinearMap.ker (μ (Z B)) := by
    apply J_le
    · simp [Z,mul_side,prod,hl,hj]
    · exact mul_side _ _ _ _
    · exact side_P B D he (by omega) _
    exact side_P B D he (by omega) _
  rw [map_add,LinearMap.add_apply,h1,add_zero,map_smul,LinearMap.smul_apply,
    LinearMap.mem_ker.mp (hz hv),smul_zero]

theorem mod_line (he : 3 ≤ e) (hD : Valid D) (hp : D.p ≠ 0)
    (hf : ∀ v ∈ powerFromOne μ 2, f v = 0) (hv : v ∈ J B)
    (x u : Vec m) (t : ℂ) : f (μ x (t • u + v)) = t*f (μ x u) := by
  rw [map_add,map_smul,map_add,map_smul,smul_eq_mul,mod_J B D he hD hp hf hv,add_zero]

theorem mod_pair (he : 3 ≤ e) (hD : Valid D) (hp : D.p ≠ 0)
    (hf : ∀ v ∈ powerFromOne μ 2, f v = 0) (hy : y ∈ J B) (hz : z ∈ J B)
    (u : Vec m) (t r : ℂ) :
    f (μ (t • u + y) (r • u + z)) = r*(t*f (μ u u)) := by
  rw [mod_line B D he hD hp hf hz,comm B D (t • u + y),mod_line B D he hD hp hf hy]

theorem aligned (he : 3 ≤ e) (hD : Valid D) (hp : D.p ≠ 0)
    {S : Sample} (h : From B D S) : S.Aligned ∧ (D.j = 0 → S.Tangent) := by
  obtain ⟨x,y,z,w,f,g,h,_,hf,_,rfl⟩ := h
  obtain ⟨r,s,_,hy',hz'⟩ := h.2 hp
  let u := r • P B (e-2) + s • Y B
  obtain ⟨a,y,hy,rfl⟩ := plus_mem B hy'
  obtain ⟨b,z,hz,rfl⟩ := plus_mem B hz'
  have h₁ := mod_pair B D he hD hp hf hy hy u a a
  have h₂ := mod_pair B D he hD hp hf hy hz u a b
  have h₃ := mod_pair B D he hD hp hf hz hz u b b
  have h₄ := mod_line B D he hD hp hf hy x u a
  have h₅ := mod_line B D he hD hp hf hz x u b
  change (probe μ x (a • u + y) (b • u + z) w f g).Aligned ∧ _
  have ha : (probe μ x (a • u + y) (b • u + z) w f g).Aligned := by
    simp only [Data.Aligned,Data.Δ,probe,h₁,h₂,h₃,h₄,h₅]
    refine ⟨?_,?_,?_⟩ <;> ring
  refine ⟨ha,fun hj ↦ ⟨ha,?_,?_⟩⟩
  all_goals
    have hJ : b • (a • u + y) - a • (b • u + z) ∈ J B := by
      rw [smul_add b (a • u) y,smul_add a (b • u) z,smul_comm b a u,add_sub_add_left_eq_sub]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ b hy) (Submodule.smul_mem _ a hz)
    have hh := congrArg g (zero_J B D he hD hp hj hJ hJ)
    generalize ey : a • u + y = Y' at h₁ h₂ h₄ hh
    generalize ez : b • u + z = Z' at h₂ h₃ h₅ hh
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,comm B D Z' Y',
      smul_eq_mul,map_zero] at hh
    change _ = _
    simp only [Data.mix,Data.perp,probe,← show u = r • P B (e-2) + s • Y B from rfl,
      ey,ez,h₁,h₂,h₃,h₄,h₅]
  · linear_combination f (μ u u)*hh
  linear_combination (f (μ x u))^2*hh

theorem mod_long (he : 4 ≤ e) (hD : Valid D) (hp : D.p ≠ 0) (hc : D.c = 0)
    (hf : ∀ v ∈ powerFromOne μ 2, f v = 0)
    {r s : ℂ} (hy : y ∈ plus B (r • P B (e-2) + s • Y B)) :
    f (μ y y) = 0 := by
  obtain ⟨a,v,hv,rfl⟩ := plus_mem B hy
  have he' : 3 ≤ e := by omega
  rw [mod_pair B D he' hD hp hf hv hv]
  have hX : f (X B) = 0 := hf _ (reach _ _ (by omega))
  have hR : f (P B (e-1)) = 0 := hf _ (reach _ _ (by omega))
  have hQ : f (P B (e-2+(e-2))) = 0 := hf _ (reach _ _ (by omega))
  have h1 := P_kill B D he' (by omega : 2 ≤ e-2) .y
  have h2 := side_P B D he' (by omega : 2 ≤ e-2) .y
  simp only [Y,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,mul_side,prod,
    mul_P B D (by omega : 0 < e-2) (by omega : 0 < e-2),h1,h2,hX,hR,hQ,
    hc,zero_smul,smul_zero,zero_add,add_zero,map_zero,mul_zero]

theorem triple_line (he : 3 ≤ e) (hD : Valid D) (hv : v ∈ J B)
    (x u : Vec m) (t : ℂ) :
    μ (μ x (t • u + v)) (t • u + v) = t^2 • μ (μ x u) u := by
  have k (a b : Vec m) : μ (μ a b) v = 0 :=
    (second B D he hD (law_mul_mem a Submodule.mem_top)).1 hv
  have h : μ (μ x v) u = 0 := by
    rw [assoc B D he hD,comm B D v,← assoc B D he hD,k]
  rw [map_add,k,add_zero,map_smul]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h,add_zero,smul_smul,sq]

end FiniteHilbert.Nine
