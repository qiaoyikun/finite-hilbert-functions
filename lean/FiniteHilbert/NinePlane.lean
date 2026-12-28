import FiniteHilbert.NinePowers

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

variable {e m : ℕ} (B : BasisAt e m) (D : Data)
local notation "μ" => law B D
local notation "Q" => P B (e-2)
local notation "R" => P B (e-1)

/-- The four vectors in J annihilate the square. A fifth vector in the
kernel of multiplication by x² can be chosen in the plane spanned by
y and the power of degree e−2. -/
def J := Submodule.span ℂ ({Z B,W B,R,X B} : Set (Vec m))

def plus (u : Vec m) := J B ⊔ Submodule.span ℂ {u}

theorem J_le (U : Submodule ℂ (Vec m)) (hz : Z B ∈ U) (hw : W B ∈ U)
    (hr : R ∈ U) (hx : X B ∈ U) : J B ≤ U := by
  apply Submodule.span_le.mpr
  intro v hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> assumption

theorem J_mem : Z B ∈ J B ∧ W B ∈ J B ∧ R ∈ J B ∧ X B ∈ J B := by
  unfold J
  refine ⟨?_,?_,?_,?_⟩ <;> apply Submodule.subset_span <;> simp

theorem plus_mem {x u : Vec m} (h : x ∈ plus B u) :
    ∃ (t : ℂ) (v : Vec m), v ∈ J B ∧ x = t • u + v := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨t,v,hv,add_comm _ _⟩

theorem plus_dim {u : Vec m} (hu : u ∉ J B) :
    finrank ℂ (plus B u) = finrank ℂ (J B) + 1 := by
  have hn : u ≠ 0 := fun h ↦ hu (h.symm ▸ Submodule.zero_mem _)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (J B) (Submodule.span ℂ {u})
  rw [(Submodule.disjoint_span_singleton_of_notMem hu).eq_bot,finrank_bot,add_zero,
    finrank_span_singleton hn] at hh
  exact hh

theorem plus_y (he : 3 ≤ e) : plus B (Y B) = K B 2 := by
  have hp (i : ℕ) (hi : 0 < i) (hu : i ≤ e) (hs : e < i+2) : P B i ∈ K B 2 := by
    rw [P,dif_pos ⟨hi,hu⟩]
    exact Submodule.subset_span ⟨.inl ⟨i-1,by omega⟩,by change e < i-1+1+2;omega,rfl⟩
  refine le_antisymm (sup_le (J_le B _ (K_mem B 2 .z) (K_mem B 2 .w)
    (hp _ (by omega) (by omega) (by omega)) (hp _ (by omega) le_rfl (by omega)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (K_mem B 2 .y))) ?_
  obtain ⟨hz,hw,hr,hx⟩ := J_mem B
  apply K_le
  · intro i _ hi hs
    rcases show i = e-1 ∨ i = e by omega with h|h <;> rw [h]
    · exact Submodule.mem_sup_left hr
    exact Submodule.mem_sup_left hx
  intro s
  cases s
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact Submodule.mem_sup_left hz
  exact Submodule.mem_sup_left hw

theorem outside_y (he : 3 ≤ e) (r : ℂ) : r • Q + Y B ∉ J B := by
  let f := B.coord (.inr .y)
  have h : J B ≤ LinearMap.ker f := by
    apply J_le <;> simp [f,Z,W,P,X,Basis.coord_apply,show 0 < e-1 by omega,show 0 < e by omega]
  intro hy
  have hz := LinearMap.mem_ker.mp (h hy)
  simp [f,P,Y,Basis.coord_apply,show 0 < e-2 by omega] at hz

theorem outside_Q (he : 3 ≤ e) : Q ∉ J B := by
  let i : Fin e := ⟨e-2-1,by omega⟩
  let f := B.coord (.inl i)
  have h : J B ≤ LinearMap.ker f := by
    have h1 : (⟨e-1-1,by omega⟩ : Fin e) ≠ i := by simp [i,Fin.ext_iff];omega
    have h2 : (⟨e-1,by omega⟩ : Fin e) ≠ i := by simp [i,Fin.ext_iff];omega
    apply J_le <;> simp [f,Z,W,P,X,Basis.coord_apply,show 0 < e-1 by omega,show 0 < e by omega,
      Finsupp.single_apply,h1,h2]
  intro hy
  have hz := LinearMap.mem_ker.mp (h hy)
  simp [f,P,i,Basis.coord_apply,show 0 < e-2 by omega] at hz

theorem second (he : 3 ≤ e) (hD : Valid D) {v : Vec m} (hv : v ∈ powerFromOne μ 1) :
    J B ≤ LinearMap.ker (μ v) ∧ ∃ a b : ℂ, μ v Q = a • X B ∧ μ v (Y B) = (b*D.p) • X B := by
  rw [powers B D he hD] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i|i,hi,rfl⟩ := hv
    · change 1 ≤ i.val at hi
      rw [← P_basis]
      have hs (s) := P_kill B D he (by omega : 2 ≤ i.val+1) s
      refine ⟨J_le B _ (hs _) (hs _) ?_ (P_X B D (by omega)),?_⟩
      · rw [LinearMap.mem_ker,mul_P B D (by omega) (by omega),P_stop B (by omega)]
      rw [mul_P B D (by omega) (by omega),hs]
      by_cases hi' : i.val = 1
      · exact ⟨1,0,by rw [one_smul,show i.val+1+(e-2) = e by omega],by simp⟩
      exact ⟨0,0,by rw [P_stop B (by omega),zero_smul],by simp⟩
    change 1 ≤ wt (e := e) (.inr i) at hi
    cases i <;> simp [wt] at hi
    refine ⟨J_le B _ (mul_side _ _ _ _) (mul_side _ _ _ _) ?_ ?_,0,1,?_,?_⟩
    · exact side_P B D he (by omega) _
    · exact side_P B D he (by omega) _
    · rw [zero_smul,comm,P_W B D he (by omega)]
    rw [one_mul]
    exact mul_side B D .w .y
  | zero => exact ⟨by simp,0,0,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨jx,a,b,ha,hb⟩ := hx
    obtain ⟨jy,c,d,hc,hd⟩ := hy
    refine ⟨?_,a+c,b+d,?_,?_⟩
    · intro w hw
      rw [LinearMap.mem_ker,map_add,LinearMap.add_apply,LinearMap.mem_ker.mp (jx hw),
        LinearMap.mem_ker.mp (jy hw),zero_add]
    · rw [map_add,LinearMap.add_apply,ha,hc,add_smul]
    rw [map_add,LinearMap.add_apply,hb,hd,add_mul,add_smul]
  | smul t x _ hx =>
    obtain ⟨jx,a,b,ha,hb⟩ := hx
    refine ⟨?_,t*a,t*b,?_,?_⟩
    · intro w hw
      rw [LinearMap.mem_ker,map_smul,LinearMap.smul_apply,LinearMap.mem_ker.mp (jx hw),smul_zero]
    · rw [map_smul,LinearMap.smul_apply,ha,smul_smul]
    rw [map_smul,LinearMap.smul_apply,hb,smul_smul,mul_assoc]

theorem passive_ker (he : 3 ≤ e) (hD : Valid D) (hp : D.p = 0) :
    ∀ v ∈ powerFromOne μ 1, K B 2 ≤ LinearMap.ker (μ v) := by
  intro v hv
  obtain ⟨h,_,b,_,hb⟩ := second B D he hD hv
  rw [← plus_y B he]
  apply sup_le h
  rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker,hb,hp,mul_zero,zero_smul]

theorem plane (he : 3 ≤ e) (hD : Valid D) {v : Vec m} (hv : v ∈ powerFromOne μ 1) :
    ∃ r s : ℂ, let u := r • Q + s • Y B
               plus B u ≤ LinearMap.ker (μ v) ∧ finrank ℂ (plus B u) = finrank ℂ (K B 2) := by
  obtain ⟨h,a,b,ha,hb⟩ := second B D he hD hv
  have h1 : Y B ∉ J B := by simpa using outside_y B he 0
  have aux (r s : ℂ) (hu : r • Q + s • Y B ∉ J B) (hs : r*a+s*(b*D.p) = 0) :
      plus B (r • Q + s • Y B) ≤ LinearMap.ker (μ v) ∧
      finrank ℂ (plus B (r • Q + s • Y B)) = finrank ℂ (K B 2) := by
    refine ⟨sup_le h ?_,by rw [← plus_y B he,plus_dim B hu,plus_dim B h1]⟩
    rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker,map_add,map_smul,map_smul,ha,hb,
      smul_smul,smul_smul,← add_smul,hs,zero_smul]
  by_cases h0 : a = 0
  · exact ⟨1,0,aux 1 0 (by simpa using outside_Q B he) (by simp [h0])⟩
  exact ⟨-(b*D.p)/a,1,aux _ _ (by rw [one_smul];apply outside_y B he)
    (by rw [div_mul_cancel₀ _ h0,one_mul,neg_add_cancel])⟩

end FiniteHilbert.Nine
