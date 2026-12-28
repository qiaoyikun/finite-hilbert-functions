import FiniteHilbert.TenPowers

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} (B : Frame k m) (D : Data)
local notation "μ" => law B D

/-- One multiplication advances the filtration by one degree. -/
theorem rise (hk : 3 ≤ k) (hp : 2 ≤ D.p) {v : Vec m} (hi : 0 < i)
    (hv : v ∈ Cut B i) (u : Vec m) : μ u v ∈ Cut B (i+1) := by
  rw [← powers B D hk hp]
  rw [← Nat.sub_add_cancel hi,← powers B D hk hp] at hv
  simpa only [Nat.sub_add_cancel hi] using law_mul_mem u hv

theorem mul_cut (hk : 3 ≤ k) (hp : 2 ≤ D.p) {x y : Vec m}
    (hi : 0 < i) (hj : 0 < j) (hx : x ∈ Cut B i) (hy : y ∈ Cut B j) :
    μ x y ∈ Cut B (i+j) := by
  induction i, hi using Nat.le_induction generalizing x with
  | base =>
    rw [Nat.add_comm]
    exact rise B D hk hp hj hy x
  | succ i hi ih =>
    rw [← powers B D hk hp,← Nat.sub_add_cancel hi,powerFromOne] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,v,hv,rfl⟩ := hx
      rw [powers B D hk hp,Nat.sub_add_cancel hi] at hv
      rw [assoc B D hk hp,show i.succ+j = i+j+1 by omega]
      exact rise B D hk hp (by omega) (ih hv) _
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,LinearMap.add_apply]
      exact Submodule.add_mem _ ha hb
    | smul t a _ ha =>
      rw [map_smul,LinearMap.smul_apply]
      exact Submodule.smul_mem _ t ha

theorem cut_zero (hk : 3 ≤ k) (hp : 2 ≤ D.p) {x y : Vec m}
    (hi : 0 < i) (hj : 0 < j) (h : k < i+j) (hx : x ∈ Cut B i) (hy : y ∈ Cut B j) :
    μ x y = 0 := by
  have ht := mul_cut B D hk hp hi hj hx hy
  rwa [cut_end B h hk, Submodule.mem_bot] at ht

theorem z_cut (hk : 3 ≤ k) {v : Vec m} (hv : v ∈ Cut B 2) : μ (Z B) v = 0 := by
  suffices Cut B 2 ≤ LinearMap.ker (μ (Z B)) from this hv
  apply cut_le
  · intro i _ _ _
    rw [LinearMap.mem_ker,comm,pz]
  · intro i _ hi _
    rw [LinearMap.mem_ker,comm,yz B D hk,if_neg (by omega)]
  omega

theorem V_add (i : ℕ) (u v : Pair) : V B i (u+v) = V B i u + V B i v := by
  simp only [V,Prod.fst_add,Prod.snd_add,add_smul]
  abel

theorem V_smul (i : ℕ) (a : ℂ) (v : Pair) : V B i (a • v) = a • V B i v := by
  simp [V,smul_add,smul_smul]

@[simp] theorem V_zero (i : ℕ) : V B i 0 = 0 := by simp [V]

theorem cut_split (hi : 2 ≤ i) {v : Vec m} (hv : v ∈ Cut B i) :
    ∃ a : Pair, ∃ w ∈ Cut B (i+1), v = V B i a + w := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨(j|j)|⟨⟩,hj,rfl⟩ := hv
    · change i-1 ≤ j.val at hj
      rw [← P_fin]
      by_cases h : j.val+1 = i
      · exact ⟨(1,0),0,Submodule.zero_mem _,by simp [V,h]⟩
      exact ⟨0,_,P_mem B (by omega) (by omega : i+1 ≤ j.val+1),by simp⟩
    · change i-1 ≤ j.val at hj
      rw [← Y_fin]
      by_cases h : j.val+1 = i
      · exact ⟨(0,1),0,Submodule.zero_mem _,by simp [V,h]⟩
      exact ⟨0,_,Y_mem B (by omega) (by omega : i+1 ≤ j.val+1),by simp⟩
    change i-1 ≤ 0 at hj
    omega
  | zero => exact ⟨0,0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,w,hw,rfl⟩ := hx
    obtain ⟨b,r,hr,rfl⟩ := hy
    exact ⟨a+b,_,Submodule.add_mem _ hw hr,by rw [V_add,add_add_add_comm]⟩
  | smul t x _ hx =>
    obtain ⟨a,w,hw,rfl⟩ := hx
    exact ⟨t • a,_,Submodule.smul_mem _ t hw,by rw [V_smul,smul_add]⟩

theorem top_write (hk : 3 ≤ k) {v : Vec m} (hv : v ∈ Cut B k) : ∃ a, v = T B a := by
  obtain ⟨a,w,hw,rfl⟩ := cut_split B (by omega) hv
  rw [cut_end B (by omega) hk,Submodule.mem_bot] at hw
  exact ⟨a,by rw [hw,add_zero]⟩

end FiniteHilbert.Ten
