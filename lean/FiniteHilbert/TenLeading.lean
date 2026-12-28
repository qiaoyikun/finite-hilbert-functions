import FiniteHilbert.TenFiltration

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} (B : Frame k m) (D : Data)
local notation "μ" => law B D

/-- Multiplication on the successive two-dimensional quotients. -/
def star (q : ℂ) (a b : Pair) : Pair :=
  (a.1*b.1+q*a.2*b.2,a.1*b.2+a.2*b.1)

def wedge (a b : Pair) := a.1*b.2-a.2*b.1

theorem wedge_star (q : ℂ) (x a b : Pair) :
    wedge (star q x a) (star q x b) = (x.1^2-q*x.2^2)*wedge a b := by
  simp only [wedge,star]
  ring

def Lead (i : ℕ) (x : Vec m) (a : Pair) :=
  ∃ c : ℂ, ∃ h ∈ Cut B (i+1), (i ≠ 1 → c = 0) ∧ x = V B i a + c • Z B + h

theorem lead (x : Vec m) : ∃ a, Lead B 1 x a := by
  have hx : x ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq];exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨(i|i)|⟨⟩,rfl⟩ := hx
    · rw [← P_fin]
      by_cases h : i.val+1 = 1
      · exact ⟨(1,0),0,0,Submodule.zero_mem _,by simp,by simp [V,h]⟩
      exact ⟨0,0,_,P_mem B (by omega) (by omega : 2 ≤ i.val+1),by simp,by simp⟩
    · rw [← Y_fin]
      by_cases h : i.val+1 = 1
      · exact ⟨(0,1),0,0,Submodule.zero_mem _,by simp,by simp [V,h]⟩
      exact ⟨0,0,_,Y_mem B (by omega) (by omega : 2 ≤ i.val+1),by simp,by simp⟩
    exact ⟨0,1,0,Submodule.zero_mem _,by simp,by simp [Z]⟩
  | zero => exact ⟨0,0,0,Submodule.zero_mem _,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,c,u,hu,_,rfl⟩ := hx
    obtain ⟨b,d,v,hv,_,rfl⟩ := hy
    exact ⟨a+b,c+d,_,Submodule.add_mem _ hu hv,by simp,by rw [V_add,add_smul];abel⟩
  | smul t x _ hx =>
    obtain ⟨a,c,u,hu,_,rfl⟩ := hx
    exact ⟨t • a,t*c,_,Submodule.smul_mem _ t hu,by simp,by rw [V_smul,smul_add,smul_add,smul_smul]⟩

theorem zz_lead (hk : 3 ≤ k) (u : Vec m) : μ (Z B) u ∈ Cut B k := by
  suffices ⊤ ≤ (Cut B k).comap (μ (Z B)) from this Submodule.mem_top
  rw [← B.span_eq,Submodule.span_le]
  rintro _ ⟨(i|i)|⟨⟩,rfl⟩ <;> rw [SetLike.mem_coe,Submodule.mem_comap,comm]
  · rw [← P_fin,pz]
    exact Submodule.zero_mem _
  · rw [← Y_fin,yz B D hk]
    split
    · exact V_mem B (by omega) le_rfl _
    exact Submodule.zero_mem _
  rw [zz]
  exact V_mem B (by omega) le_rfl _

variable {B} {x y : Vec m} {a b : Pair}

theorem Lead.of_cut (hi : 2 ≤ i) (hx : x ∈ Cut B i) : ∃ a, Lead B i x a := by
  obtain ⟨a,u,hu,he⟩ := cut_split B hi hx
  exact ⟨a,0,u,hu,fun _ ↦ rfl,by simpa using he⟩

theorem Lead.mem (h : Lead B i x a) (hi : 0 < i) : x ∈ Cut B i := by
  obtain ⟨c,u,hu,hc,rfl⟩ := h
  by_cases h : i = 1
  · rw [h,cut_one];exact Submodule.mem_top
  rw [hc h,zero_smul,add_zero]
  exact Submodule.add_mem _ (V_mem B hi le_rfl a) (cut_anti B (by omega) hu)

theorem Lead.top (h : Lead B k x a) (hk : 3 ≤ k) : x = T B a := by
  obtain ⟨c,u,hu,hc,rfl⟩ := h
  rw [cut_end B (by omega) hk,Submodule.mem_bot] at hu
  rw [hc (by omega),zero_smul,hu,add_zero,add_zero]

theorem Lead.pure (B : Frame k m) (i : ℕ) (a : Pair) : Lead B i (V B i a) a :=
  ⟨0,0,Submodule.zero_mem _,fun _ ↦ rfl,by simp⟩

theorem Lead.add_high (h : Lead B i x a) (hy : y ∈ Cut B (i+1)) :
    Lead B i (x+y) a := by
  obtain ⟨c,u,hu,hc,rfl⟩ := h
  exact ⟨c,_,Submodule.add_mem _ hu hy,hc,add_assoc _ _ _⟩

theorem Lead.add (h : Lead B i x a) (h' : Lead B i y b) :
    Lead B i (x+y) (a+b) := by
  obtain ⟨c,u,hu,hc,rfl⟩ := h
  obtain ⟨d,v,hv,hd,rfl⟩ := h'
  exact ⟨c+d,_,Submodule.add_mem _ hu hv,fun h ↦ by simp [hc h,hd h],
    by rw [V_add,add_smul];abel⟩

theorem Lead.scale (h : Lead B i x a) (t : ℂ) : Lead B i (t • x) (t • a) := by
  obtain ⟨c,u,hu,hc,rfl⟩ := h
  exact ⟨t*c,_,Submodule.smul_mem _ t hu,fun h ↦ by simp [hc h],
    by rw [V_smul,smul_add,smul_add,smul_smul]⟩

theorem lead_P (B : Frame k m) (i : ℕ) : Lead B i (P B i) (1,0) := by
  simpa [V] using Lead.pure B i (1,0)

theorem lead_Y (B : Frame k m) (i : ℕ) : Lead B i (Y B i) (0,1) := by
  simpa [V] using Lead.pure B i (0,1)

variable (B)

theorem lead_yy (hp : 2 ≤ D.p) (hi : 0 < i) :
    Lead B (i+1) (μ (Y B 1) (Y B i)) (D.quad,0) := by
  rw [yy B D hp (by omega) hi,square,show 1-1+(i-1) = i-1 by omega]
  have hh := Submodule.smul_mem _ D.b (P_mem B (by omega) (by omega : i+1+1 ≤ i-1+D.p+1))
  apply Lead.add_high _ hh
  by_cases h : D.p = 2
  · rw [h,show i-1+2 = i+1 by omega]
    simpa [Data.quad,h] using (lead_P B (i+1)).scale D.a
  exact ⟨0,_,Submodule.smul_mem _ D.a (P_mem B (by omega) (by omega : i+1+1 ≤ i-1+D.p)),
    fun _ ↦ rfl,by simp [Data.quad,h,V]⟩

theorem lead_V (hp : 2 ≤ D.p) (hi : 0 < i) (a b : Pair) :
    Lead B (i+1) (μ (V B 1 a) (V B i b)) (star D.quad a b) := by
  have hxx : Lead B (i+1) (μ (P B 1) (P B i)) (1,0) := by
    rw [pp B D (by omega) hi,Nat.add_comm]
    exact lead_P _ _
  have hxy : Lead B (i+1) (μ (P B 1) (Y B i)) (0,1) := by
    rw [py B D (by omega) hi,Nat.add_comm]
    exact lead_Y _ _
  have hyx : Lead B (i+1) (μ (Y B 1) (P B i)) (0,1) := by
    rw [yp B D (by omega) hi,Nat.add_comm]
    exact lead_Y _ _
  have h := (((hxx.scale a.1).add (hyx.scale a.2)).scale b.1).add
    (((hxy.scale a.1).add ((lead_yy B D hp hi).scale a.2)).scale b.2)
  simp only [V,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add]
  simp only [smul_add] at h
  convert h using 1
  ext <;> simp [star] <;> ring

theorem Z_high (hk : 3 ≤ k) (hi : 0 < i) (b : Pair) :
    μ (Z B) (V B i b) ∈ Cut B (i+1+1) := by
  by_cases h : i = 1
  · exact cut_anti B (by omega) (zz_lead B D hk _)
  rw [z_cut B D hk (V_mem B hi (by omega) _)]
  exact Submodule.zero_mem _

variable {B}

theorem Lead.mul (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hi : 0 < i)
    (hx : Lead B 1 x a) (hy : Lead B i y b) :
    Lead B (i+1) (μ x y) (star D.quad a b) := by
  obtain ⟨d,v,hv,hd,rfl⟩ := hy
  rw [map_add,map_add]
  apply Lead.add_high _ (rise B D hk hp (by omega) hv _)
  have hz : μ x (d • Z B) ∈ Cut B (i+1+1) := by
    by_cases h : i = 1
    · rw [map_smul,comm]
      exact Submodule.smul_mem _ _ (cut_anti B (by omega) (zz_lead B D hk _))
    rw [hd h,zero_smul,map_zero]
    exact Submodule.zero_mem _
  apply Lead.add_high _ hz
  obtain ⟨c,u,hu,_,rfl⟩ := hx
  have hu' := mul_cut B D hk hp (by decide : 0 < 2) hi hu (V_mem B hi le_rfl b)
  rw [show 2+i = i+1+1 by omega] at hu'
  rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply]
  exact ((lead_V B D hp hi a b).add_high
    (Submodule.smul_mem _ c (Z_high B D hk hi b))).add_high hu'

theorem top_mul (hk : 3 ≤ k) (hp : 2 ≤ D.p)
    (hx : Lead B 1 x a) (hy : Lead B (k-1) y b) :
    μ x y = T B (star D.quad a b) := by
  have h := Lead.mul D hk hp (by omega) hx hy
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  exact h.top hk

end FiniteHilbert.Ten
