import FiniteHilbert.NineAligned

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

variable {m : ℕ} (B : BasisAt 3 m) (D : Data)
local notation "μ" => law B D
local notation "U" => P B 1

/-- A double binary cubic root gives a direction with square in m³. -/
theorem double_direction (hD : Valid D) (hp : D.p ≠ 0)
    (hd : D.c^2 + 4*D.a^3*D.p = 0) :
    ∃ q : ℂ, μ (q • U + Y B) (q • U + Y B) = D.f • X B := by
  have ha : D.a ≠ 0 := by
    intro h
    obtain ⟨hb,hj,hl⟩ := active_side D hD hp
    have hc : D.c = 0 := by simpa [h] using hd
    simpa [h,hb,hc,hj,hl] using hD.1
  let q := -D.c/(2*D.a)
  have hq : q^2 + D.a*D.p = 0 := by
    unfold q
    field_simp
    linear_combination hd
  have hq' : 2*q*D.a+D.c = 0 := by unfold q;field_simp;ring
  refine ⟨q,?_⟩
  have hxy : μ U (Y B) = D.a • W B := by
    rw [Y,P_side B D (by decide) (by decide)]
    simp [mixed,first]
  have hyy : μ (Y B) (Y B) =
      D.c • W B + (D.a*D.p) • P B 2 + D.f • X B := mul_side B D .y .y
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    mul_P B D (by decide : 0 < 1) (by decide : 0 < 1),comm B D (Y B) U,hxy,hyy]
  have h : q • q • P B 2 + (D.a*D.p) • P B 2 = 0 := by
    rw [smul_smul,← add_smul,← sq,hq,zero_smul]
  have h' : q • D.a • W B + q • D.a • W B + D.c • W B = 0 := by
    rw [smul_smul,← add_smul,← add_smul,← two_mul,← mul_assoc,hq',zero_smul]
  rw [show 1+1 = 2 by decide]
  calc
    _ = (q • q • P B 2 + (D.a*D.p) • P B 2) +
        (q • D.a • W B + q • D.a • W B + D.c • W B) + D.f • X B := by rw [smul_add];abel
    _ = _ := by rw [h,h',zero_add,zero_add]

theorem modulo_direction (q : ℂ) (x : Vec m) :
    ∃ a : ℂ, x - a • U ∈ plus B (q • U + Y B) := by
  let V := plus B (q • U + Y B)
  obtain ⟨hz,hw,hr,hx⟩ := J_mem B
  have hs : x ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq];exact Submodule.mem_top
  induction hs using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨i|i,rfl⟩ := hx'
    · rw [← P_basis]
      fin_cases i
      · exact ⟨1,by change U - (1 : ℂ) • U ∈ V;simp⟩
      · exact ⟨0,by rw [zero_smul,sub_zero];exact Submodule.mem_sup_left hr⟩
      exact ⟨0,by rw [zero_smul,sub_zero];exact Submodule.mem_sup_left hx⟩
    cases i
    · refine ⟨-q,?_⟩
      rw [neg_smul,sub_neg_eq_add,add_comm]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact ⟨0,by rw [zero_smul,sub_zero];exact Submodule.mem_sup_left hz⟩
    exact ⟨0,by rw [zero_smul,sub_zero];exact Submodule.mem_sup_left hw⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [add_smul,add_sub_add_comm];exact V.add_mem ha hb⟩
  | smul t x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨t*a,by rw [← smul_smul,← smul_sub];exact V.smul_mem t ha⟩

theorem top_ann (v : Vec m) : μ (X B) v = 0 := by
  have h : μ (X B) = 0 := by
    apply B.ext
    rintro (i|i)
    · rw [← P_basis,comm,P_X B D (by omega),LinearMap.zero_apply]
    exact P_kill B D (by decide) (by decide) i
  rw [h,LinearMap.zero_apply]

variable {f : Dual ℂ (Vec m)} {x y u v : Vec m}

theorem square_zero (hD : Valid D) (hp : D.p ≠ 0) (hn : μ u u = D.f • X B)
    (hf : ∀ v ∈ powerFromOne μ 2, f v = 0) (hv : v ∈ plus B u) (x : Vec m) :
    f (μ v v) = 0 ∧ μ x (μ v v) = 0 := by
  obtain ⟨t,w,hw,rfl⟩ := plus_mem B hv
  constructor
  · rw [mod_pair B D (by decide) hD hp hf hw hw,hn,map_smul,hf _ (reach B D (by decide)),
      smul_zero,mul_zero,mul_zero]
  rw [← assoc B D (by decide) hD,triple_line B D (by decide) hD hw,assoc B D (by decide) hD,
    hn,map_smul,comm B D x,top_ann,smul_zero,smul_zero]

theorem square_expand (f : Dual ℂ (Vec m)) (x y : Vec m) (a b : ℂ) :
    f (μ (a • y - b • x) (a • y - b • x)) =
      a^2*f (μ y y)-2*a*b*f (μ x y)+b^2*f (μ x x) := by
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,comm B D y x,smul_eq_mul,
    smul_sub]
  ring

/-- Eliminate the coordinates of the double direction. The extra factor
g(x³) removes the open condition on x and is one at the target. -/
theorem eliminate (hD : Valid D) (hp : D.p ≠ 0) (hd : D.c^2 + 4*D.a^3*D.p = 0)
    (hf : ∀ v ∈ powerFromOne μ 2, f v = 0) (hf' : f (μ x x) = 0) (g : Dual ℂ (Vec m))
    (hy : μ (μ x x) y = 0) :
    g (μ (μ x x) x) *
      (g (μ (μ x x) x)*f (μ y y)^2 + 4*f (μ x y)^2*g (μ (μ x y) y)) = 0 := by
  obtain ⟨q,hq⟩ := double_direction B D hD hp hd
  obtain ⟨a,ha⟩ := modulo_direction B q x
  obtain ⟨b,hb⟩ := modulo_direction B q y
  let V := plus B (q • U + Y B)
  by_cases h : a = 0
  · rw [h,zero_smul,sub_zero] at ha
    have hx := (square_zero B D hD hp hq hf ha x).2
    rw [comm B D (μ x x) x,hx,map_zero,zero_mul]
  have hv : a • y - b • x ∈ V := by
    have hh := V.sub_mem (V.smul_mem a hb) (V.smul_mem b ha)
    rwa [smul_sub,smul_sub,smul_comm a b U,sub_sub_sub_cancel_right] at hh
  obtain ⟨h1,h2⟩ := square_zero B D hD hp hq hf hv x
  rw [square_expand,hf',mul_zero,add_zero] at h1
  have hz : (g.comp (μ x)) (μ (a • y - b • x) (a • y - b • x)) = 0 := by
    rw [LinearMap.comp_apply,h2,map_zero]
  rw [square_expand,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    ← assoc B D (by decide) hD,← assoc B D (by decide) hD,← assoc B D (by decide) hD,
    hy,map_zero,mul_zero,sub_zero] at hz
  apply mul_eq_zero_of_right
  apply mul_left_cancel₀ (pow_ne_zero 4 h)
  rw [mul_zero]
  linear_combination g (μ (μ x x) x)*(a^2*f (μ y y)+2*a*b*f (μ x y))*h1 +
    4*a^2*f (μ x y)^2*hz

def Sample.Double (S : Sample) :=
  S.t * (S.t*S.c^2+4*S.a^2*S.u) = 0 ∧ S.t * (S.t*S.l^2+4*S.b^2*S.v) = 0

theorem cubic (hD : Valid D) (hp : D.p ≠ 0) (hd : D.c^2 + 4*D.a^3*D.p = 0)
    {S : Sample} (h : From B D S) : S.Double := by
  obtain ⟨x,y,z,w,f,g,h,_,hf,hf',rfl⟩ := h
  obtain ⟨r,s,hu,hy,hz⟩ := h.2 hp
  have hh : plus B (r • P B (3-2) + s • Y B) ≤ LinearMap.ker (μ (μ x x)) :=
    sup_le (second B D (by decide) hD (law_mul_mem x Submodule.mem_top)).1
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
  exact ⟨eliminate B D hD hp hd hf hf' g (hh hy),eliminate B D hD hp hd hf hf' g (hh hz)⟩

theorem long_zero {e m : ℕ} (B : BasisAt e m) (he : 4 ≤ e)
    (hD : Valid D) (hp : D.p ≠ 0) (hd : D.c = 0) {S : Sample} (h : From B D S) :
    S.c = 0 ∧ S.l = 0 := by
  obtain ⟨x,y,z,w,f,g,h,_,hf,_,rfl⟩ := h
  obtain ⟨r,s,_,hy,hz⟩ := h.2 hp
  exact ⟨mod_long B D he hD hp hd hf hy,mod_long B D he hD hp hd hf hz⟩

end FiniteHilbert.Nine
