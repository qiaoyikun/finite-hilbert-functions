import FiniteHilbert.TernaryPowers

/-!
# The transverse triple product

Two elements in Ann(m³) and a third, arbitrary element have product
in the socle line ℂ x^e. It only depends on their linear parts.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Twelve
open Spine

variable {m e : ℕ} (B : BasisAt e m) (C : Pair)

def Y := B (.inr .y)
def Z := B (.inr .z)

def front : EndVec m :=
  B.constr ℂ fun a ↦ if size a = 1 then B a else 0

theorem front_basis (a) : front B (B a) = if size a = 1 then B a else 0 :=
  Basis.constr_basis _ _ _ _

theorem decompose (x : Vec m) :
    ∃ t p q : ℂ, front B x = t • P B 1 + p • Y B + q • Z B := by
  have hx : x ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq];exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [front_basis]
    rcases i with i|i
    · simp only [size,xp,yp,zp, Nat.add_zero]
      by_cases hi : i.val+1 = 1
      · exact ⟨1,0,0,by rw [if_pos hi,← P_basis,hi];simp⟩
      exact ⟨0,0,0,by rw [if_neg hi];simp⟩
    cases i
    · exact ⟨0,1,0,by simp [size,xp,yp,zp,Y]⟩
    · exact ⟨0,0,1,by simp [size,xp,yp,zp,Z]⟩
    all_goals exact ⟨0,0,0,by simp [size,xp,yp,zp]⟩
  | zero => exact ⟨0,0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨t,p,q,hx⟩ := hx
    obtain ⟨s,a,b,hy⟩ := hy
    refine ⟨t+s,p+a,q+b,?_⟩
    simp only [map_add,hx,hy,add_smul]
    abel
  | smul t x _ hx =>
    obtain ⟨s,p,q,hx⟩ := hx
    exact ⟨t*s,t*p,t*q,by simp only [map_smul,hx,smul_add,smul_smul]⟩

theorem decompose_K (he : 4 ≤ e) {x : Vec m} (hx : x ∈ K B 3) :
    ∃ p q : ℂ, front B x = p • Y B + q • Z B := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [front_basis]
    rcases i with i|i
    · change e < i.val+1+3 at hi
      simp only [size,xp,yp,zp,Nat.add_zero]
      exact ⟨0,0,by rw [if_neg (show i.val+1 ≠ 1 by omega)];simp⟩
    cases i
    · exact ⟨1,0,by simp [size,xp,yp,zp,Y]⟩
    · exact ⟨0,1,by simp [size,xp,yp,zp,Z]⟩
    all_goals exact ⟨0,0,by simp [size,xp,yp,zp]⟩
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,q,hx⟩ := hx
    obtain ⟨a,b,hy⟩ := hy
    exact ⟨p+a,q+b,by rw [map_add,hx,hy,add_smul,add_smul,add_add_add_comm]⟩
  | smul t x _ hx =>
    obtain ⟨p,q,hx⟩ := hx
    exact ⟨t*p,t*q,by simp only [map_smul,hx,smul_add,smul_smul]⟩

def tri (β : Law m) (x y z : Vec m) := β (β x y) z

theorem word (he : 4 ≤ e) {i j k p q r u v w : ℕ}
    (h : 0 < i+j+k) (h' : 0 < p+q+r) (h'' : 0 < u+v+w) :
    tri (law B C) (W B C i j k) (W B C p q r) (W B C u v w) =
      W B C (i+p+u) (j+q+v) (k+r+w) := by
  rw [tri,mul B C he h h',mul B C he (by omega) h'']

theorem large (i : Key e) (hi : selected 3 i) : 0 < yp i + zp i ∨ e < xp i+3 := by
  rcases i with i|i
  · exact .inr hi
  cases i <;> simp [xp,yp,zp]

private theorem tri_basis (he : 4 ≤ e) (i j k : Key e)
    (hi : selected 3 i) (hj : selected 3 j) :
    tri (law B C) (B i) (B j) (B k) =
      tri (law B C) (front B (B i)) (front B (B j)) (front B (B k)) := by
  rw [front_basis,front_basis,front_basis]
  by_cases hl : size i = 1 ∧ size j = 1 ∧ size k = 1
  · rw [if_pos hl.1,if_pos hl.2.1,if_pos hl.2.2]
  have hh : tri (law B C) (B i) (B j) (B k) = 0 := by
    rw [← W_basis B C i,← W_basis B C j,← W_basis B C k,
      word B C he (pos i) (pos j) (pos k)]
    have ha := large i hi
    have hb := large j hj
    have hu := pos i
    have hv := pos j
    have hw := pos k
    unfold size at hu hv hw hl
    by_cases hq : 0 < yp i+yp j+yp k + (zp i+zp j+zp k)
    · exact W_stop B C hq (by omega)
    exact W_high B C he (by omega)
  rw [hh]
  split_ifs <;> simp [tri]
  omega

theorem tri_front (he : 4 ≤ e) {u v : Vec m} (hu : u ∈ K B 3) (hv : v ∈ K B 3)
    (w : Vec m) : tri (law B C) u v w = tri (law B C) (front B u) (front B v) (front B w) := by
  unfold tri
  induction hu using Submodule.span_induction <;>
    try solve | simp_all only [map_add,map_smul,map_zero,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.zero_apply]
  rename_i u hu
  obtain ⟨i,hi,rfl⟩ := hu
  induction hv using Submodule.span_induction <;>
    try solve | simp_all only [map_add,map_smul,map_zero,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.zero_apply]
  rename_i v hv
  obtain ⟨j,hj,rfl⟩ := hv
  have h (k) := tri_basis B C he i j k hi hj
  unfold tri at h
  rw [← B.sum_repr w]
  simp only [map_sum,map_smul,h]


theorem yyx (he : 4 ≤ e) :
    tri (law B C) (Y B) (Y B) (P B 1) = C.u • P B e := by
  rw [← W_pure B C 1]
  change tri (law B C) (W B C 0 1 0) (W B C 0 1 0) (W B C 1 0 0) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem yyy (he : 4 ≤ e) :
    tri (law B C) (Y B) (Y B) (Y B) = C.a • P B e := by
  change tri (law B C) (W B C 0 1 0) (W B C 0 1 0) (W B C 0 1 0) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem yyz (he : 4 ≤ e) :
    tri (law B C) (Y B) (Y B) (Z B) = C.b • P B e := by
  change tri (law B C) (W B C 0 1 0) (W B C 0 1 0) (W B C 0 0 1) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem yzx (he : 4 ≤ e) :
    tri (law B C) (Y B) (Z B) (P B 1) = C.v • P B e := by
  rw [← W_pure B C 1]
  change tri (law B C) (W B C 0 1 0) (W B C 0 0 1) (W B C 1 0 0) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem yzy (he : 4 ≤ e) :
    tri (law B C) (Y B) (Z B) (Y B) = C.b • P B e := by
  change tri (law B C) (W B C 0 1 0) (W B C 0 0 1) (W B C 0 1 0) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem yzz (he : 4 ≤ e) :
    tri (law B C) (Y B) (Z B) (Z B) = C.c • P B e := by
  change tri (law B C) (W B C 0 1 0) (W B C 0 0 1) (W B C 0 0 1) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem zyx (he : 4 ≤ e) :
    tri (law B C) (Z B) (Y B) (P B 1) = C.v • P B e := by
  rw [← W_pure B C 1]
  change tri (law B C) (W B C 0 0 1) (W B C 0 1 0) (W B C 1 0 0) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem zyy (he : 4 ≤ e) :
    tri (law B C) (Z B) (Y B) (Y B) = C.b • P B e := by
  change tri (law B C) (W B C 0 0 1) (W B C 0 1 0) (W B C 0 1 0) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem zyz (he : 4 ≤ e) :
    tri (law B C) (Z B) (Y B) (Z B) = C.c • P B e := by
  change tri (law B C) (W B C 0 0 1) (W B C 0 1 0) (W B C 0 0 1) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem zzx (he : 4 ≤ e) :
    tri (law B C) (Z B) (Z B) (P B 1) = C.w • P B e := by
  rw [← W_pure B C 1]
  change tri (law B C) (W B C 0 0 1) (W B C 0 0 1) (W B C 1 0 0) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem zzy (he : 4 ≤ e) :
    tri (law B C) (Z B) (Z B) (Y B) = C.c • P B e := by
  change tri (law B C) (W B C 0 0 1) (W B C 0 0 1) (W B C 0 1 0) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

theorem zzz (he : 4 ≤ e) :
    tri (law B C) (Z B) (Z B) (Z B) = C.d • P B e := by
  change tri (law B C) (W B C 0 0 1) (W B C 0 0 1) (W B C 0 0 1) = _
  rw [word B C he (by decide) (by decide) (by decide),W_edge B C (by decide) (by decide)]
  rfl

def Pair.val (p q r s t i j : ℂ) : ℂ :=
  p*r*(t*C.u+i*C.a+j*C.b) + (p*s+q*r)*(t*C.v+i*C.b+j*C.c) +
    q*s*(t*C.w+i*C.c+j*C.d)

theorem eval (he : 4 ≤ e) {x y z : Vec m} {p q r s t i j : ℂ}
    (hy : y ∈ K B 3) (hz : z ∈ K B 3)
    (hy' : front B y = p • Y B + q • Z B)
    (hz' : front B z = r • Y B + s • Z B)
    (hx' : front B x = t • P B 1 + i • Y B + j • Z B) :
    tri (law B C) y z x = C.val p q r s t i j • P B e := by
  rw [tri_front B C he hy hz,hx',hy',hz']
  simp only [tri,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  have hyyx := yyx B C he
  have hyyy := yyy B C he
  have hyyz := yyz B C he
  have hyzx := yzx B C he
  have hyzy := yzy B C he
  have hyzz := yzz B C he
  have hzyx := zyx B C he
  have hzyy := zyy B C he
  have hzyz := zyz B C he
  have hzzx := zzx B C he
  have hzzy := zzy B C he
  have hzzz := zzz B C he
  unfold tri at hyyx hyyy hyyz hyzx hyzy hyzz
  unfold tri at hzyx hzyy hzyz hzzx hzzy hzzz
  rw [hyyx,hyyy,hyyz,hyzx,hyzy,hyzz,hzyx,hzyy,hzyz,hzzx,hzzy,hzzz]
  simp only [smul_smul,← add_smul]
  congr 1
  unfold Pair.val
  ring

end FiniteHilbert.Twelve
