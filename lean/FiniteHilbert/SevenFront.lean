import FiniteHilbert.SevenKernel

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

variable {e m k : ℕ} (B : BasisAt e m) (D : Data)

def front : EndVec m := B.constr ℂ fun i ↦ if size i = 1 then B i else 0

theorem front_basis (i) : front B (B i) = if size i = 1 then B i else 0 :=
  Basis.constr_basis _ _ _ _

theorem all_K (x : Vec m) : x ∈ K B e := by
  have h : ⊤ ≤ K B e := by
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    exact ⟨i,by cases i <;> simp [selected],rfl⟩
  exact h Submodule.mem_top

theorem decompose (x : Vec m) : ∃ p q : ℂ, front B x = p • P B 1 + q • Y B := by
  have hx := all_K B x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,_,rfl⟩ := hx
    rw [front_basis]
    rcases i with i|i
    · simp only [size,xp,yp,Nat.add_zero]
      by_cases hi : i.val+1 = 1
      · exact ⟨1,0,by rw [if_pos hi,← P_basis,hi];simp⟩
      exact ⟨0,0,by rw [if_neg hi];simp⟩
    cases i
    · exact ⟨0,1,by simp [size,xp,yp,Y]⟩
    all_goals exact ⟨0,0,by simp [size,xp,yp]⟩
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,q,hx⟩ := hx
    obtain ⟨a,b,hy⟩ := hy
    exact ⟨p+a,q+b,by rw [map_add,hx,hy,add_smul,add_smul,add_add_add_comm]⟩
  | smul t x _ hx =>
    obtain ⟨p,q,hx⟩ := hx
    exact ⟨t*p,t*q,by simp only [map_smul,hx,smul_add,smul_smul]⟩

theorem decompose_K (hk : k < e) {y : Vec m} (hy : y ∈ K B k) :
    ∃ t : ℂ, front B y = t • Y B := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [front_basis]
    rcases i with i|i
    · change e < i.val+1+k at hi
      simp only [size,xp,yp,Nat.add_zero]
      exact ⟨0,by rw [if_neg (show i.val+1 ≠ 1 by omega)];simp⟩
    cases i
    · exact ⟨1,by simp [size,xp,yp,Y]⟩
    all_goals exact ⟨0,by simp [size,xp,yp]⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hx⟩ := hx
    obtain ⟨q,hy⟩ := hy
    exact ⟨p+q,by rw [map_add,hx,hy,add_smul]⟩
  | smul t x _ hx =>
    obtain ⟨p,hx⟩ := hx
    exact ⟨t*p,by rw [map_smul,hx,smul_smul]⟩

def tri (β : Law m) (x y z : Vec m) := β (β x y) z

theorem word (he : 5 ≤ e) {i j p q u v : ℕ}
    (h : 0 < i+j) (h' : 0 < p+q) (h'' : 0 < u+v) :
    tri (law B D) (W B D i j) (W B D p q) (W B D u v) = W B D (i+p+u) (j+q+v) := by
  rw [tri,mul B D he h h',mul B D he (by omega) h'']

theorem large (i : Key e) (hi : selected k i) : 0 < yp i ∨ e < xp i+k := by
  rcases i with i|i
  · exact .inr hi
  cases i <;> simp [yp]

variable {N : Type} [AddCommGroup N] [Module ℂ N] (L : Vec m →ₗ[ℂ] N) {n : ℕ}

def High (k n : ℕ) : Prop :=
  ∀ i j l : Key e, selected k i → selected k j → selected n l →
    4 ≤ size i + size j + size l → L (W B D (xp i+xp j+xp l) (yp i+yp j+yp l)) = 0

theorem tri_basis (he : 5 ≤ e) (h : High B D L k n) (i j l : Key e)
    (hi : selected k i) (hj : selected k j) (hl : selected n l) :
    L (tri (law B D) (B i) (B j) (B l)) =
      L (tri (law B D) (front B (B i)) (front B (B j)) (front B (B l))) := by
  rw [front_basis,front_basis,front_basis]
  by_cases ht : size i = 1 ∧ size j = 1 ∧ size l = 1
  · rw [if_pos ht.1,if_pos ht.2.1,if_pos ht.2.2]
  have hh : L (tri (law B D) (B i) (B j) (B l)) = 0 := by
    by_cases h1 : i = .inr .r
    · subst i;rw [tri,R_left B D he,map_zero]
    by_cases h2 : j = .inr .r
    · subst j;rw [tri,comm B D (B i),R_left B D he,map_zero]
    by_cases h3 : l = .inr .r
    · subst l;rw [tri,comm,R_right B D he,map_zero]
    rw [← W_basis B D i h1,← W_basis B D j h2,← W_basis B D l h3,word B D he (pos i) (pos j) (pos l)]
    have := pos i
    have := pos j
    have := pos l
    exact h i j l hi hj hl (by omega)
  rw [hh]
  split_ifs <;> simp [tri]
  omega

theorem tri_front (he : 5 ≤ e) (h : High B D L k n) {u v w : Vec m}
    (hu : u ∈ K B k) (hv : v ∈ K B k) (hw : w ∈ K B n) :
    L (tri (law B D) u v w) = L (tri (law B D) (front B u) (front B v) (front B w)) := by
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
  induction hw using Submodule.span_induction <;>
    try solve | simp_all only [map_add,map_smul,map_zero]
  rename_i w hw
  obtain ⟨l,hl,rfl⟩ := hw
  exact tri_basis B D L he h i j l hi hj hl

theorem leading (he : 5 ≤ e) (hL : ∀ v ∈ powerFromOne (law B D) 3, L v = 0) :
    High B D L e e := by
  intro i j l _ _ _ h
  unfold size at h
  exact hL _ (reach B D he (by omega))

theorem residual (he : 5 ≤ e) (hd : D.d = 0) : High B D L 3 e := by
  intro i j l hi hj _ h
  have h1 := large i hi
  have h2 := large j hj
  have h3 := pos l
  unfold size at h h3
  by_cases hq : 0 < yp i+yp j+yp l
  · rcases eq_or_lt_of_le (show 4 ≤ xp i+xp j+xp l+(yp i+yp j+yp l) by omega) with ht|ht
    · rw [W_four B D hq ht.symm,hd,mul_zero,zero_smul,map_zero]
    rw [W_stop B D hq ht,map_zero]
  rw [W_high B D he (by omega),map_zero]

theorem deep (he : 7 ≤ e) (hb : D.b = 0) (hc : D.c = 0) : High B D L 4 4 := by
  intro i j l hi hj hl h
  have h1 := large i hi
  have h2 := large j hj
  have h3 := large l hl
  have h4 := pos i
  have h5 := pos j
  have h6 := pos l
  unfold size at h h4 h5 h6
  by_cases hq : 0 < yp i+yp j+yp l
  · rcases eq_or_lt_of_le (show 4 ≤ xp i+xp j+xp l+(yp i+yp j+yp l) by omega) with ht|ht
    · rw [W_four B D hq ht.symm]
      have hh : yp i+yp j+yp l-1 = 2 ∨ yp i+yp j+yp l-1 = 3 := by omega
      rcases hh with hh|hh <;> simp [hh,Data.Q,hb,hc]
    rw [W_stop B D hq ht,map_zero]
  rw [W_high B D (by omega) (by omega),map_zero]

theorem yxx (he : 5 ≤ e) : tri (law B D) (Y B) (P B 1) (P B 1) =
    D.a • R B + D.u • X B := by
  rw [← W_pure B D 1]
  change tri (law B D) (W B D 0 1) (W B D 1 0) (W B D 1 0) = _
  rw [word B D he (by decide) (by decide) (by decide),W_three B D (by decide) (by decide)]
  simp [Data.Q,show D.U 1 = D.u from rfl]

theorem yyx (he : 5 ≤ e) : tri (law B D) (Y B) (Y B) (P B 1) =
    D.b • R B + (D.a*D.d) • P B (e-1) + D.v • X B := by
  rw [← W_pure B D 1]
  change tri (law B D) (W B D 0 1) (W B D 0 1) (W B D 1 0) = _
  rw [word B D he (by decide) (by decide) (by decide),W_three B D (by decide) (by decide)]
  rfl

theorem yxy (he : 5 ≤ e) : tri (law B D) (Y B) (P B 1) (Y B) =
    tri (law B D) (Y B) (Y B) (P B 1) := by
  rw [tri,tri,assoc B D he,comm B D (P B 1),assoc B D he]

theorem yyy (he : 5 ≤ e) : tri (law B D) (Y B) (Y B) (Y B) =
    D.c • R B + (D.b*D.d) • P B (e-1) + D.w • X B := by
  change tri (law B D) (W B D 0 1) (W B D 0 1) (W B D 0 1) = _
  rw [word B D he (by decide) (by decide) (by decide),W_three B D (by decide) (by decide)]
  rfl

theorem deep_cube (he : 7 ≤ e) (hb : D.b = 0) (hc : D.c = 0) (hw : D.w = 0)
    {y : Vec m} (hy : y ∈ K B 4) : tri (law B D) y y y = 0 := by
  have he' : 5 ≤ e := by omega
  obtain ⟨t,ht⟩ := decompose_K B (by omega) hy
  have hh := tri_front B D _ he' (deep B D LinearMap.id he hb hc) hy hy hy
  simp only [LinearMap.id_apply,ht] at hh
  rw [hh]
  have hh' := yyy B D he'
  unfold tri at hh' ⊢
  simp [hh',hb,hc,hw]

end FiniteHilbert.Seven
