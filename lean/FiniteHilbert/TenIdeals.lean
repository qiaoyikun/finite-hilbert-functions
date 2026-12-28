import FiniteHilbert.TenCorrection

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D


/-- The binary leading algebra is ℂ[t]/(t²-q). Its norm controls
invertibility, and its one-dimensional ideals control the two digits. -/
def normQ (q : ℂ) (a : Pair) := a.1^2-q*a.2^2

def Stable (q : ℂ) (L : Submodule ℂ Pair) :=
  ∀ a : Pair, ∀ b ∈ L, star q a b ∈ L

def ray (t : ℂ) : Submodule ℂ Pair :=
  LinearMap.ker ((LinearMap.fst ℂ ℂ ℂ) - t • LinearMap.snd ℂ ℂ ℂ)

variable {q t : ℂ} {a b : Pair} {L : Submodule ℂ Pair}

theorem ray_mem : a ∈ ray t ↔ a.1 = t*a.2 := by
  simp [ray,LinearMap.mem_ker,sub_eq_zero]

theorem stable_ray (ht : t^2 = q) : Stable q (ray t) := by
  intro a b hb
  rw [ray_mem] at hb ⊢
  simp only [star,hb,← ht]
  ring

theorem stable_bot (q : ℂ) : Stable q ⊥ := by
  intro a b hb
  rw [Submodule.mem_bot] at hb ⊢
  simp [star,hb]

theorem wedge_ray (ha : a ∈ ray t) (hb : b ∈ ray t) : wedge a b = 0 := by
  rw [ray_mem] at ha hb
  rw [wedge,ha,hb]
  ring

theorem ray_of_null (h : normQ q a = 0) : ∃ t, t^2 = q ∧ a ∈ ray t := by
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < 2)
  rw [normQ,← mul_pow,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg] at h
  rcases h with h|h
  · exact ⟨t,rfl,ray_mem.mpr h⟩
  exact ⟨-t,by ring,ray_mem.mpr (by rw [neg_mul];exact h)⟩

theorem common_ray (ha : normQ q a = 0) (hb : normQ q b = 0) (h : wedge a b = 0) :
    ∃ t, t^2 = q ∧ a ∈ ray t ∧ b ∈ ray t := by
  obtain ⟨t,ht,h₁⟩ := ray_of_null ha
  by_cases h₂ : a.2 = 0
  · obtain ⟨u,hu,h₃⟩ := ray_of_null hb
    exact ⟨u,hu,ray_mem.mpr (by rw [ray_mem.mp h₁,h₂,mul_zero,mul_zero]),h₃⟩
  refine ⟨t,ht,h₁,ray_mem.mpr (mul_left_cancel₀ h₂ ?_)⟩
  rw [wedge,ray_mem.mp h₁] at h
  linear_combination -h

theorem Stable.reflect (hL : Stable q L) (ha : normQ q a ≠ 0)
    (hb : star q a b ∈ L) : b ∈ L := by
  have hh := hL (a.1,-a.2) _ hb
  have he : star q (a.1,-a.2) (star q a b) = normQ q a • b := by
    ext <;> simp [star,normQ] <;> ring
  rwa [he,Submodule.smul_mem_iff _ ha] at hh

theorem gate_norm (hk : 3 ≤ k) (hp : 2 ≤ D.p) {p : Read m}
    (hx : Lead B 1 x a) (hg : gate k μ p x y ≠ 0) : normQ D.quad a ≠ 0 := by
  obtain ⟨u,hu⟩ := Lead.of_cut (by omega) (pow_mem B D hk hp x (by omega : 0 < k-1))
  obtain ⟨v,hv⟩ := Lead.of_cut (by omega) (prev B D hk hp x y)
  rw [gate,← prev_pow hk,← prev_mul hk,top_mul D hk hp hx hu,
    top_mul D hk hp hx hv,top_bracket,wedge_star] at hg
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg).2).1

def InTop (B : Frame k m) (L : Submodule ℂ Pair) (w : Vec m) := ∃ b ∈ L, w = T B b

theorem InTop.zero (h : InTop B ⊥ x) : x = 0 := by
  obtain ⟨b,hb,rfl⟩ := h
  rw [Submodule.mem_bot] at hb
  simp [hb,T]

theorem InTop.bracket_zero (p : Read m) (hx : InTop B (ray t) x)
    (hy : InTop B (ray t) y) : bracket p x y = 0 := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [top_bracket,wedge_ray ha hb,mul_zero]

theorem InTop.scale (h : InTop B L x) (s : ℂ) : InTop B L (s • x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,Submodule.smul_mem _ _ ha,(V_smul _ _ _ _).symm⟩

theorem InTop.add (h : InTop B L x) (h' : InTop B L y) : InTop B L (x+y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨_,Submodule.add_mem _ ha hb,(V_add _ _ _ _).symm⟩


/-- If x acts invertibly between the last two powers, knowing that
xz lies in a given ideal forces every yz to lie in the same ideal. -/
theorem inTop_all (hk : 3 ≤ k) (hp : 2 ≤ D.p) {p : Read m}
    (hg : gate k μ p x y ≠ 0) (hL : Stable D.quad L) (hz : z ∈ Cut B (k-1))
    (hx : InTop B L (μ x z)) (w : Vec m) : InTop B L (μ w z) := by
  obtain ⟨a,ha⟩ := lead B x
  obtain ⟨b,hb⟩ := Lead.of_cut (by omega) hz
  obtain ⟨c,hc⟩ := lead B w
  obtain ⟨d,hd,he⟩ := hx
  rw [top_mul D hk hp ha hb] at he
  have hh := hL.reflect (gate_norm hk hp ha hg)
    (show star D.quad a b ∈ L by rwa [T_inj B hk he])
  exact ⟨_,hL c _ hh,top_mul D hk hp hc hb⟩

theorem inTop_back (hk : 3 ≤ k) (hp : 2 ≤ D.p) {p : Read m}
    (hg : gate k μ p x y ≠ 0) (hL : Stable D.quad L) (hz : InTop B L z) :
    InTop B L (μ y (back k μ p x y z)) := by
  apply inTop_all hk hp hg hL (back_mem hk hp p x y z)
  obtain ⟨a,ha,rfl⟩ := hz
  rw [back_mul hk hp p x y (V_mem B (by omega) le_rfl a)]
  exact (InTop.scale ⟨a,ha,rfl⟩ _)

theorem inTop_pair (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hz : z ∈ J B) (hM : D.M ∈ L) :
    InTop B L (μ z z) := by
  obtain ⟨s,w,hw,rfl⟩ := J_split hz
  have ht := cut_anti B (by omega : 2 ≤ k-1) hw
  rw [map_add μ,LinearMap.add_apply,map_smul μ,LinearMap.smul_apply,map_add,
    map_smul,zz,z_cut B D hk ht,add_zero,LinearMap.mem_ker.mp (J_ann hk hp ht hz),add_zero]
  exact ((InTop.scale ⟨D.M,hM,rfl⟩ s).scale s)

theorem inTop_Z (hk : 3 ≤ k) (hM : D.M ∈ L) (hN : D.N ∈ L) (w : Vec m) :
    InTop B L (μ w (Z B)) := by
  obtain ⟨a,c,u,hu,_,rfl⟩ := lead B w
  rw [comm,map_add,z_cut B D hk hu,add_zero,map_add,map_smul,zz,V,map_add,
    map_smul,map_smul,comm B D (Z B) (P B 1),pz,smul_zero,zero_add,
    comm B D (Z B) (Y B 1),yz B D hk,if_pos rfl]
  exact (InTop.scale ⟨D.N,hN,rfl⟩ _).add (InTop.scale ⟨D.M,hM,rfl⟩ _)

theorem inTop_mixed (hk : 3 ≤ k) (hp : 2 ≤ D.p) {p : Read m}
    (hg : gate k μ p x y ≠ 0) (hL : Stable D.quad L) (hz : z ∈ J B)
    (hx : μ x z = 0) (hM : D.M ∈ L) (hN : D.N ∈ L) : InTop B L (μ y z) := by
  obtain ⟨s,w,hw,rfl⟩ := J_split hz
  rw [map_add,map_smul] at hx ⊢
  refine ((inTop_Z (B := B) hk hM hN y).scale s).add (inTop_all hk hp hg hL hw ?_ _)
  rw [eq_neg_of_add_eq_zero_right hx,← neg_smul]
  exact (inTop_Z hk hM hN x).scale _

end FiniteHilbert.Ten
