import FiniteHilbert.TenTests
import FiniteHilbert.TenIdeals

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D


/-- A determinant which reads the binary norm on the reference frame. -/
def checkNorm (k : ℕ) (s : Point m) (v : Vec m) :=
  bracket s.p v (s.β s.y (back k s.β s.p s.x s.y v))

theorem norm_read (hk : 3 ≤ k) (hD : Valid k D) (a : Pair) :
    checkNorm k (base B D hk) (T B a) = normQ D.quad a := by
  simp only [checkNorm,base,back_read hk,
    top_mul D hk hD.1 (lead_Y B 1) (Lead.pure B (k-1) a),top_bracket,read_bracket]
  simp [normQ,wedge,star]
  ring

theorem norm_zero (hk : 3 ≤ k) (hD : Valid k D) {s : Point m} (hs : Good B D s)
    {a : ℂ} (ha : a^2 = D.quad) (hv : InTop B (ray a) x) :
    checkNorm k s x = 0 := by
  obtain ⟨he,_,_,hg⟩ := hs
  rw [he] at hg
  rw [checkNorm,he]
  exact hv.bracket_zero _ (inTop_back hk hD.1 hg (stable_ray ha) hv)

def Point.M (s : Point m) := s.β s.z s.z
def Point.N (s : Point m) := s.β s.y s.z

theorem testM : VTest (Point.M (m := m)) := VTest.z.mul VTest.z
theorem testN : VTest (Point.N (m := m)) := VTest.y.mul VTest.z

theorem read_M (hk : 3 ≤ k) : (base B D hk).M = T B D.M := zz B D

theorem read_N (hk : 3 ≤ k) : (base B D hk).N = T B D.N := by
  simp [base,Point.N,yz B D hk]

theorem Good.left (hk : 3 ≤ k) (hD : Valid k D) {s : Point m} (h : Good B D s)
    {L : Submodule ℂ Pair} (hM : D.M ∈ L) : InTop B L s.M := by
  rw [Point.M,h.1]
  exact inTop_pair hk hD.1 h.2.1 hM

theorem Good.right (hk : 3 ≤ k) (hD : Valid k D) {s : Point m} (h : Good B D s)
    {L : Submodule ℂ Pair} (hL : Stable D.quad L) (hM : D.M ∈ L) (hN : D.N ∈ L) :
    InTop B L s.N := by
  obtain ⟨he,hz,hx,hg⟩ := h
  rw [he] at hx hg
  rw [Point.N,he]
  exact inTop_mixed hk hD.1 hg hL hz hx hM hN

variable {E : Data} (hk : 3 ≤ k) (hD : Valid k D) (hE : Valid k E)
    (h : Degenerates (law B D) (law B E))
include hk hD hE h

theorem transfer_null {f : Point m → Vec m} (hf : VTest f)
    {t : ℂ} (ht : t^2 = D.quad) (hs : ∀ s, Good B D s → InTop B (ray t) (f s))
    {v : Pair} (hv : f (base B E hk) = T B v) : normQ E.quad v = 0 := by
  have hp : Test (fun s ↦ checkNorm k s (f s)) := hf.br (VTest.y.mul (hf.back k))
  have he := hp.transfer hk hD hE h (fun s h' ↦ norm_zero hk hD h' ht (hs s h'))
  rwa [hv,norm_read hk hE] at he

def Data.null (D : Data) := normQ D.quad D.M = 0
def Data.aligned (D : Data) := D.null ∧ normQ D.quad D.N = 0 ∧ wedge D.M D.N = 0

theorem null_le (hM : D.null) : E.null := by
  obtain ⟨t,ht,hm⟩ := ray_of_null hM
  exact transfer_null hk hD hE h testM ht (fun _ h' ↦ h'.left hk hD hm) (read_M hk)

theorem aligned_le (ha : D.aligned) : E.aligned := by
  obtain ⟨t,ht,hm,hn⟩ := common_ray ha.1 ha.2.1 ha.2.2
  have hh (s) (hs : Good B D s) := hs.right hk hD (stable_ray ht) hm hn
  refine ⟨null_le hk hD hE h ha.1,transfer_null hk hD hE h testN ht hh (read_N hk),?_⟩
  have hv := (testM.br testN).transfer hk hD hE h
    (fun s hs ↦ (hs.left hk hD hm).bracket_zero _ (hh s hs))
  rw [read_M,read_N,top_bracket] at hv
  simpa only [base,read_bracket,one_mul] using hv

theorem zero_M_le (hM : D.M = 0) : E.M = 0 :=
  testM.transfer hk hD hE h (fun _ hs ↦
    (hs.left hk hD (show D.M ∈ (⊥ : Submodule ℂ Pair) by rwa [Submodule.mem_bot])).zero) (read_M hk)

theorem zero_N_le (hM : D.M = 0) (hN : D.N = 0) : E.N = 0 :=
  testN.transfer hk hD hE h (fun _ hs ↦
    (hs.right hk hD (stable_bot _) (show D.M ∈ (⊥ : Submodule ℂ Pair) by rwa [Submodule.mem_bot])
      (show D.N ∈ (⊥ : Submodule ℂ Pair) by rwa [Submodule.mem_bot])).zero) (read_N hk)

end FiniteHilbert.Ten
