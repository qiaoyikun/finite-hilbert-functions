import FiniteHilbert.NineProbe

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

variable {e m : ℕ} (B : BasisAt e m) (D : Data)
local notation "μ" => law B D

/-- Write an arbitrary input and a transverse input modulo the square. -/
theorem decompose (he : 3 ≤ e) (hD : Valid D) (x : Vec m) :
    ∃ a b c : ℂ, ∃ h ∈ powerFromOne μ 1, x = a • P B 1 + b • Y B + c • Z B + h := by
  have hx : x ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq];exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i|i,rfl⟩ := hx
    · rw [← P_basis]
      by_cases hi : i.val+1 = 1
      · exact ⟨1,0,0,0,Submodule.zero_mem _,by simp [hi]⟩
      exact ⟨0,0,0,_,reach B D (by omega : 1 < i.val+1),by simp⟩
    cases i
    · exact ⟨0,1,0,0,Submodule.zero_mem _,by simp [Y]⟩
    · exact ⟨0,0,1,0,Submodule.zero_mem _,by simp [Z]⟩
    exact ⟨0,0,0,_,W_mem B D he hD,by simp [W]⟩
  | zero => exact ⟨0,0,0,0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,c,h,hh,rfl⟩ := hx
    obtain ⟨p,q,r,k,hk,rfl⟩ := hy
    exact ⟨a+p,b+q,c+r,_,Submodule.add_mem _ hh hk,by simp only [add_smul];abel⟩
  | smul t x _ hx =>
    obtain ⟨a,b,c,h,hh,rfl⟩ := hx
    exact ⟨t*a,t*b,t*c,_,Submodule.smul_mem _ t hh,by simp only [smul_add,smul_smul]⟩

theorem decompose_J (he : 3 ≤ e) (hD : Valid D) {x : Vec m} (hx : x ∈ J B) :
    ∃ a : ℂ, ∃ h ∈ powerFromOne μ 1, x = a • Z B + h := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨1,0,Submodule.zero_mem _,by simp⟩
    · exact ⟨0,_,W_mem B D he hD,by simp⟩
    · exact ⟨0,_,reach B D (by omega : 1 < e-1),by simp⟩
    exact ⟨0,_,reach B D (by omega : 1 < e),by simp [X]⟩
  | zero => exact ⟨0,0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,h,hh,rfl⟩ := hx
    obtain ⟨b,k,hk,rfl⟩ := hy
    exact ⟨a+b,_,Submodule.add_mem _ hh hk,by rw [add_smul,add_add_add_comm]⟩
  | smul t x _ hx =>
    obtain ⟨a,h,hh,rfl⟩ := hx
    exact ⟨t*a,_,Submodule.smul_mem _ t hh,by rw [smul_add,smul_smul]⟩

def yz (u v : ℂ) := u • Y B + v • Z B

theorem decompose_K (he : 3 ≤ e) (hD : Valid D) {x : Vec m} (hx : x ∈ K B 2) :
    ∃ u v : ℂ, ∃ h ∈ powerFromOne μ 1, x = yz B u v + h := by
  rw [← plus_y B he] at hx
  obtain ⟨u,k,hk,rfl⟩ := plus_mem B hx
  obtain ⟨v,h,hh,rfl⟩ := decompose_J B D he hD hk
  exact ⟨u,v,h,hh,(add_assoc _ _ _).symm⟩

theorem yz_mem (u v : ℂ) : yz B u v ∈ K B 2 :=
  Submodule.add_mem _ (Submodule.smul_mem _ u (K_mem B 2 .y))
    (Submodule.smul_mem _ v (K_mem B 2 .z))

theorem omit_square (f : Dual ℂ (Vec m)) (hf : ∀ v ∈ powerFromOne μ 2, f v = 0)
    {u v : Vec m} (hv : v ∈ powerFromOne μ 1) (w : Vec m) :
    f (μ (u+v) w) = f (μ u w) := by
  rw [map_add,LinearMap.add_apply,map_add,comm B D v,hf _ (law_mul_mem w hv),add_zero]

theorem omit_square' (f : Dual ℂ (Vec m)) (hf : ∀ v ∈ powerFromOne μ 2, f v = 0)
    {u v : Vec m} (hv : v ∈ powerFromOne μ 1) (w : Vec m) :
    f (μ w (u+v)) = f (μ w u) := by
  rw [comm B D w,omit_square B D f hf hv,comm]

end FiniteHilbert.Nine
