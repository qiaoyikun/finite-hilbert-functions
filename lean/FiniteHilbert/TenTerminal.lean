import FiniteHilbert.TenTests

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D


/- At p = k the product on cleaned vectors, modulo the mixed top
word R, is the binary form with coefficients a,d,m on y,z. -/

def tag (B : Frame k m) (p : Read m) (w : Vec m) := bracket p w (Y B k)

theorem tag_T (B : Frame k m) (p : Read m) (a : Pair) :
    tag B p (T B a) = bracket p (P B k) (Y B k) * a.1 := by
  simpa [tag,wedge,T,V] using top_bracket B p a (0,1)

@[simp] theorem tag_zero (B : Frame k m) (p : Read m) : tag B p 0 = 0 := by
  simp [tag,bracket,wedge]

theorem tag_add (B : Frame k m) (p : Read m) (u v : Vec m) :
    tag B p (u+v) = tag B p u + tag B p v := by
  simp [tag,bracket,wedge];ring

theorem tag_smul (B : Frame k m) (p : Read m) (a : ℂ) (v : Vec m) :
    tag B p (a • v) = a * tag B p v := by
  simp [tag,bracket,wedge];ring

def Tail (B : Frame k m) := Mixed B 2 ⊔ Cut B (k-1)
def Side (B : Frame k m) (x : Vec m) (b c : ℂ) :=
  ∃ u ∈ Tail B, x = b • Y B 1 + c • Z B + u

theorem side_clean (hx : x ∈ Clean B (k-1)) : ∃ b c, Side B x b c := by
  obtain ⟨b,c,u,hu,v,hv,rfl⟩ := clean_split hx
  exact ⟨b,c,_,Submodule.add_mem_sup hu hv,by abel⟩

theorem side_J (hx : x ∈ J B) : ∃ c, Side B x 0 c := by
  obtain ⟨c,u,hu,rfl⟩ := J_split hx
  exact ⟨c,u,Submodule.mem_sup_right hu,by simp⟩

theorem tail_le (B : Frame k m) (hk : 3 ≤ k) : Tail B ≤ Cut B 2 :=
  sup_le (mixed_le B (by decide)) (cut_anti B (by omega))

variable {b c r s : ℂ}

theorem Side.lead (hk : 3 ≤ k) (h : Side B x b c) : Lead B 1 x (0,b) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨c,u,tail_le B hk hu,by simp,by simp [V]⟩

theorem terminal_YY (hk : 3 ≤ k) (hp : D.p = k) :
    μ (Y B 1) (Y B 1) = D.a • P B k := by
  rw [yy B D (by omega) (by omega) (by omega),square,hp]
  simp [P_zero B (by omega : k < k+1)]

theorem tail_mixed_zero (hk : 3 ≤ k) (hp : D.p = k) (hx : x ∈ Mixed B 2)
    (hy : y ∈ Mixed B 1) : μ x y = 0 := by
  have h := mixed_mul (D := D) (by omega) (by decide) (by decide) hx hy
  rwa [cut_end B (by omega) hk,Submodule.mem_bot] at h

theorem tail_square_zero (hk : 3 ≤ k) (hp : D.p = k) (hx : x ∈ Tail B)
    (hy : y ∈ Tail B) : μ x y = 0 := by
  have h (u v) (hu : u ∈ Cut B (k-1)) (hv : v ∈ Tail B) : μ u v = 0 :=
    cut_zero B D hk (by omega) (by omega) (by omega) (by omega) hu (tail_le _ hk hv)
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add μ,LinearMap.add_apply,h _ _ hv hy,add_zero]
  obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add,comm B D u t,h _ _ ht (Submodule.mem_sup_left hu),add_zero]
  exact tail_mixed_zero hk hp hu (mixed_anti B (by decide) hw)

theorem tag_Y_tail (hk : 3 ≤ k) (hp : D.p = k) (p : Read m) (hx : x ∈ Tail B) :
    tag B p (μ (Y B 1) x) = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,ha⟩ := Lead.of_cut (by omega) hv
  rw [map_add,comm B D (Y B 1) u,tail_mixed_zero hk hp hu (mixed_Y B le_rfl),
    zero_add,top_mul D hk (by omega) (lead_Y B 1) ha,tag_T]
  simp [star,Data.quad,hp,show k ≠ 2 by omega]

theorem tag_side_tail (hk : 3 ≤ k) (hp : D.p = k) (p : Read m)
    (hx : Side B x b c) (hy : y ∈ Tail B) : tag B p (μ x y) = 0 := by
  obtain ⟨u,hu,rfl⟩ := hx
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,tag_add,tag_smul,
    tail_square_zero (D := D) hk hp hu hy,z_cut B D hk (tail_le _ hk hy),tag_zero,
    tag_Y_tail hk hp p hy,mul_zero,add_zero]


theorem side_product (hk : 3 ≤ k) (hp : D.p = k) (p : Read m)
    (hx : Side B x b c) (hy : Side B y r s) :
    tag B p (μ x y) = bracket p (P B k) (Y B k) *
      (b*r*D.a+(b*s+c*r)*D.d+c*s*D.m) := by
  obtain ⟨v,hv,rfl⟩ := hy
  rw [map_add,tag_add,tag_side_tail hk hp p hx hv,add_zero]
  have h : Side B (r • Y B 1 + s • Z B) r s :=
    ⟨0,Submodule.zero_mem _,by rw [add_zero]⟩
  obtain ⟨u,hu,rfl⟩ := hx
  rw [map_add μ,LinearMap.add_apply,tag_add,comm B D u,tag_side_tail hk hp p h hu,add_zero]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,tag_add,tag_smul,
    terminal_YY (B := B) hk hp,comm B D (Z B) (Y B 1),yz B D hk,if_true,zz,tag_T,
    Data.M,Data.N]
  unfold tag
  ring

theorem side_top (hk : 3 ≤ k) (hp : D.p = k) (x : Vec m) (hy : Side B y b c) :
    ∃ t : ℂ, shift μ x (k-1) y = t • Y B k := by
  obtain ⟨a,ha⟩ := lead B x
  rw [top_shift hk (by omega : 2 ≤ D.p) (by decide) (by omega) ha (hy.lead hk),
    show D.quad = 0 by simp [Data.quad,hp,show k ≠ 2 by omega],iter_side]
  exact ⟨a.1^(k-1) * b,by simp [T,V]⟩

def transverse (k : ℕ) (s : Point m) := clean k s.β s.p s.x s.y (k-2)
def terminalProbe (k : ℕ) (s : Point m) (u v : Vec m) :=
  bracket s.p (s.β u v) (shift s.β s.x (k-1) (transverse k s))

def θ (k : ℕ) (s : Point m) := terminalProbe k s (transverse k s) (transverse k s)
def δ (k : ℕ) (s : Point m) := terminalProbe k s (transverse k s) s.z
def η (k : ℕ) (s : Point m) := terminalProbe k s s.z s.z

theorem testθ (k : ℕ) : Test (θ (m := m) k) :=
  ((VTest.clean k).mul (VTest.clean k)).br ((VTest.clean k).shift (k-1))

theorem testδ (k : ℕ) : Test (δ (m := m) k) :=
  ((VTest.clean k).mul VTest.z).br ((VTest.clean k).shift (k-1))

theorem testη (k : ℕ) : Test (η (m := m) k) :=
  (VTest.z.mul VTest.z).br ((VTest.clean k).shift (k-1))

theorem terminal_base (hk : 3 ≤ k) (hD : Valid k D) (hp : D.p = k) :
    θ k (base B D hk) = D.a ∧ δ k (base B D hk) = D.d ∧ η k (base B D hk) = D.m := by
  have hv : transverse k (base B D hk) = Y B 1 := clean_Y_eq hk hD (by omega)
  have ht (u v : Vec m) : terminalProbe k (base B D hk) u v = tag B (read B hk) (μ u v) := by
    rw [terminalProbe,hv]
    simp [base,tag,shift_Y B D (by decide : 0 < 1),show 1+(k-1)=k by omega]
  have h₀ : tag B (read B hk) (P B k) = 1 := read_bracket B hk
  simp only [θ,δ,η,ht,hv,show (base B D hk).z = Z B from rfl,terminal_YY hk hp,
    tag_smul,h₀,mul_one,yz B D hk,if_true,zz,tag_T,read_bracket,one_mul,Data.M,Data.N,
    and_self]


theorem terminal_change (hk : 3 ≤ k) (hD : Valid k D) (hp : D.p = k)
    {s : Point m} (hs : Good B D s) :
    ∃ u b c f : ℂ,
      θ k s = u * (b^2 * D.a + 2*b*c*D.d + c^2 * D.m) ∧
      δ k s = u * f * (b*D.d + c*D.m) ∧ η k s = u * f^2 * D.m := by
  obtain ⟨he,hz,_,_⟩ := hs
  have ht : transverse k s ∈ Clean B (k-1) := by
    rw [transverse,he]
    simpa only [show k-2+1=k-1 by omega] using
      clean_mem (B := B) hk hD (by omega : k-2+2 ≤ D.p) s.p s.x s.y
  obtain ⟨b,c,hv⟩ := side_clean ht
  obtain ⟨f,hf⟩ := side_J hz
  obtain ⟨t,ht⟩ := side_top hk hp s.x hv
  have hh (u v : Vec m) : terminalProbe k s u v = t * tag B s.p (μ u v) := by
    rw [terminalProbe,he,ht,bracket_smul];rfl
  refine ⟨t * bracket s.p (P B k) (Y B k),b,c,f,?_⟩
  rw [θ,δ,η,hh,hh,hh,side_product hk hp _ hv hv,side_product hk hp _ hv hf,
    side_product hk hp _ hf hf]
  exact ⟨by ring,by ring,by ring⟩

def Data.det (D : Data) := D.a*D.m-D.d*D.d
def Data.trivial (D : Data) := D.a = 0 ∧ D.d = 0 ∧ D.m = 0

variable {E : Data} (hk : 3 ≤ k) (hD : Valid k D) (hE : Valid k E)
    (h : Degenerates (law B D) (law B E)) (hp : D.p = k) (hq : E.p = k)
include hk hD hE h hp hq

theorem det_le (hd : D.det = 0) : E.det = 0 := by
  have hT := ((testθ (m := m) k).mul (testη k)).sub ((testδ k).mul (testδ k))
  have he := hT.transfer hk hD hE h (by
    intro s hs
    obtain ⟨u,b,c,f,h₁,h₂,h₃⟩ := terminal_change hk hD hp hs
    rw [h₁,h₂,h₃]
    unfold Data.det at hd
    linear_combination u^2 * b^2 * f^2 * hd)
  obtain ⟨ha,hb,hc⟩ := terminal_base (B := B) hk hE hq
  rwa [ha,hb,hc] at he

theorem trivial_le (hd : D.trivial) : E.trivial := by
  have ht (s) (hs : Good B D s) : θ k s = 0 ∧ δ k s = 0 ∧ η k s = 0 := by
    obtain ⟨u,b,c,f,h₁,h₂,h₃⟩ := terminal_change hk hD hp hs
    simp [h₁,h₂,h₃,hd.1,hd.2.1,hd.2.2]
  obtain ⟨ha,hb,hc⟩ := terminal_base (B := B) hk hE hq
  exact ⟨ha.symm.trans ((testθ k).transfer hk hD hE h (fun _ hs ↦ (ht _ hs).1)),
    hb.symm.trans ((testδ k).transfer hk hD hE h (fun _ hs ↦ (ht _ hs).2.1)),
    hc.symm.trans ((testη k).transfer hk hD hE h (fun _ hs ↦ (ht _ hs).2.2))⟩

end FiniteHilbert.Ten
