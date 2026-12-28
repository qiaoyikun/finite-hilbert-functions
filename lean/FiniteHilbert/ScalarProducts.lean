import FiniteHilbert.ScalarKernel

/-!
The d-fold product with two entries in K depends only on the linear
terms of all d arguments. If the tail ends in degree d, K is everything.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.ScalarTail

variable {m e d : ℕ} (B : Frame e d m) (c : Coeff)

theorem K_all (he : e ≤ d) (u : Vec m) : u ∈ K B := by
  suffices (⊤ : Submodule ℂ (Vec m)) ≤ K B from this Submodule.mem_top
  rw [← B.span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i,show kept i by unfold kept; have := pos i; omega,rfl⟩

theorem P_ne (he : 0 < e) : P B e ≠ 0 := by
  rw [P,dif_pos ⟨he,le_rfl⟩]
  exact B.ne_zero _

def tri (β : Law m) (u v w : Vec m) := β (β u v) w
def quad (β : Law m) (u v w z : Vec m) := β (β u v) (β w z)

theorem tri_word {a b p q r s : ℕ} (hd : 2 ≤ d) (he : d ≤ e)
    (h : 0 < a+b) (h' : 0 < p+q) (h'' : 0 < r+s) :
    tri (law B c) (W B c a b) (W B c p q) (W B c r s) = W B c (a+p+r) (b+q+s) := by
  rw [tri,mul B c hd he h h',mul B c hd he (by omega) h'']

theorem quad_word {a b p q r s t u : ℕ} (hd : 2 ≤ d) (he : d ≤ e)
    (h : 0 < a+b) (h' : 0 < p+q) (h'' : 0 < r+s) (h''' : 0 < t+u) :
    quad (law B c) (W B c a b) (W B c p q) (W B c r s) (W B c t u) =
      W B c (a+p+(r+t)) (b+q+(s+u)) := by
  rw [quad,mul B c hd he h h',mul B c hd he h'' h''',mul B c hd he (by omega) (by omega)]

private theorem tri_basis (hd : d = 3) (he : d ≤ e) (i j k : Idx e d)
    (hi : kept i) (hj : kept j) :
    tri (law B c) (B i) (B j) (B k) =
      tri (law B c) (front B (B i)) (front B (B j)) (front B (B k)) := by
  have h := pos i
  have h' := pos j
  have h'' := pos k
  rw [front_basis,front_basis,front_basis]
  by_cases hl : xp i+yp i = 1 ∧ xp j+yp j = 1 ∧ xp k+yp k = 1
  · rw [if_pos hl.1,if_pos hl.2.1,if_pos hl.2.2]
  have hh : tri (law B c) (B i) (B j) (B k) = 0 := by
    rw [← W_basis B c i,← W_basis B c j,← W_basis B c k,
      tri_word B c (by omega) he h h' h'']
    unfold kept at hi hj
    by_cases hq : 0 < yp i + yp j + yp k
    · exact W_stop B c hq (by omega)
    exact W_high B c he (by omega)
  rw [hh]
  split_ifs <;> simp [tri]
  omega

private theorem quad_basis (hd : d = 4) (he : d ≤ e) (i j k l : Idx e d)
    (hi : kept i) (hj : kept j) :
    quad (law B c) (B i) (B j) (B k) (B l) =
      quad (law B c) (front B (B i)) (front B (B j)) (front B (B k)) (front B (B l)) := by
  have h := pos i
  have h' := pos j
  have h'' := pos k
  have h''' := pos l
  rw [front_basis,front_basis,front_basis,front_basis]
  by_cases hl : xp i+yp i = 1 ∧ xp j+yp j = 1 ∧ xp k+yp k = 1 ∧ xp l+yp l = 1
  · rw [if_pos hl.1,if_pos hl.2.1,if_pos hl.2.2.1,if_pos hl.2.2.2]
  have hh : quad (law B c) (B i) (B j) (B k) (B l) = 0 := by
    rw [← W_basis B c i,← W_basis B c j,← W_basis B c k,← W_basis B c l,
      quad_word B c (by omega) he h h' h'' h''']
    unfold kept at hi hj
    by_cases hq : 0 < yp i + yp j + (yp k + yp l)
    · exact W_stop B c hq (by omega)
    exact W_high B c he (by omega)
  rw [hh]
  split_ifs <;> simp [quad]
  omega

theorem tri_front (hd : d = 3) (he : d ≤ e) {u v : Vec m} (hu : u ∈ K B) (hv : v ∈ K B)
    (w : Vec m) : tri (law B c) u v w = tri (law B c) (front B u) (front B v) (front B w) := by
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
  have h (k) := tri_basis B c hd he i j k hi hj
  unfold tri at h
  rw [← B.sum_repr w]
  simp only [map_sum,map_smul,h]

theorem quad_front (hd : d = 4) (he : d ≤ e) {u v : Vec m} (hu : u ∈ K B) (hv : v ∈ K B)
    (w z : Vec m) : quad (law B c) u v w z =
      quad (law B c) (front B u) (front B v) (front B w) (front B z) := by
  unfold quad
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
  have h (k l) := quad_basis B c hd he i j k l hi hj
  unfold quad at h
  rw [← B.sum_repr w,← B.sum_repr z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,h]

end FiniteHilbert.ScalarTail
