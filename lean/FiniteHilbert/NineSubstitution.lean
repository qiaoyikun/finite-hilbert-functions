import FiniteHilbert.NineVectors
import FiniteHilbert.NineTransform

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

variable {e m : ℕ} (B : BasisAt e m) (D : Data)
local notation "μ" => law B D

variable {x y z h k : Vec m} {u v r s : ℂ}

theorem drop_high (he : 3 ≤ e) (hD : Valid D) (hp : D.p = 0)
    (hy : y ∈ K B 2) (hh : h ∈ powerFromOne μ 1) (hk : k ∈ powerFromOne μ 1)
    (ey : y = yz B u v + h) (ez : z = yz B r s + k) :
    μ y z = μ (yz B u v) (yz B r s) := by
  have ha : μ k y = 0 := passive_ker B D he hD hp k hk hy
  have hb : μ h (yz B r s) = 0 := passive_ker B D he hD hp h hh (yz_mem B r s)
  rw [ez,map_add,comm B D y k,ha,add_zero,ey,map_add,LinearMap.add_apply,hb,add_zero]

theorem pass_yz (hp : D.p = 0) (f : Dual ℂ (Vec m)) (u v r s : ℂ) :
    f (μ (yz B u v) (yz B r s)) =
      u*r*(f (W B)*D.c+f (X B)*D.f)+(u*s+v*r)*(f (W B)*D.d+f (X B)*D.g)+
        v*s*(f (W B)*D.l+f (X B)*D.j) := by
  simp only [yz,Y,Z,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,mul_side,
    prod,hp,mul_zero,zero_smul,add_zero,smul_eq_mul]
  ring

theorem pass_mixed (he : 3 ≤ e) (hp : D.p = 0) (f : Dual ℂ (Vec m))
    (hf : ∀ v ∈ powerFromOne μ 2, f v = 0) (a b c u v : ℂ) :
    f (μ (a • P B 1 + b • Y B + c • Z B) (yz B u v)) =
    u*(f (W B)*(a*D.a+b*D.c+c*D.d)) + v*(f (W B)*(a*D.b+b*D.d+c*D.l)) := by
  have hX : f (X B) = 0 := hf _ (reach B D (by omega))
  simp only [yz,Y,Z,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,mul_side,
    P_side B D he (by decide : 0 < 1),mixed,first,if_true,prod,hp,mul_zero,zero_smul,add_zero,
    hX,smul_eq_mul]
  ring

theorem substitute (he : 3 ≤ e) (hD : Valid D) (hp : D.p = 0)
    {S : Sample} (hs : From B D S) :
    ∃ a b c l n m u v r s : ℂ, S.toData = ((D.move a b c).output l n m).pull u v r s := by
  obtain ⟨x,y,z,w,f,g,h,hW,hf,_,rfl⟩ := hs
  obtain ⟨hy,hz⟩ := h.1 hp
  obtain ⟨a,b,c,H,hH,hx⟩ := decompose B D he hD x
  obtain ⟨u,v,h,hh,ey⟩ := decompose_K B D he hD hy
  obtain ⟨r,s,k,hk,ez⟩ := decompose_K B D he hD hz
  have hw : μ y w = 0 := (comm _ _ _ _).trans (passive_ker B D he hD hp w hW hy)
  have hX : f (X B) = 0 := hf _ (reach B D (by omega))
  have a1 := drop_high B D he hD hp hy hh hh ey ey
  have a2 := drop_high B D he hD hp hy hh hk ey ez
  have a3 := drop_high B D he hD hp hz hk hk ez ez
  refine ⟨a,b,c,f (W B),g (W B),g (X B),u,v,r,s,?_⟩
  simp only [probe,hw,map_zero,a1,a2,a3,pass_yz B D hp,hX]
  rw [hx,omit_square B D f hf hH,omit_square B D f hf hH,ey,ez,omit_square' B D f hf hh,
    omit_square' B D f hf hk,pass_mixed B D he hp f hf,pass_mixed B D he hp f hf]
  simp only [Data.pull,Data.output,Data.move,Data.mk.injEq]
  repeat' first | constructor | ring

theorem passive_tests (he : 3 ≤ e) (hD : Valid D) (hp : D.p = 0)
    {S : Sample} (hs : From B D S) : S.p = 0 ∧ Data.Tests D S.toData := by
  obtain ⟨a,b,c,l,n,m,u,v,r,s,heq⟩ := substitute B D he hD hp hs
  rw [heq]
  exact ⟨rfl,((D.move_tests a b c).trans (Data.output_tests _ l n m)).trans
    (Data.pull_tests _ u v r s)⟩

end FiniteHilbert.Nine
