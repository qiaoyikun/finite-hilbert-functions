import FiniteHilbert.TenIterate

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D

def J (B : Frame k m) := Submodule.span ℂ {Z B} ⊔ Cut B (k-1)

theorem Z_mem (B : Frame k m) : Z B ∈ J B :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

theorem J_split (hx : x ∈ J B) : ∃ c : ℂ, ∃ v ∈ Cut B (k-1), x = c • Z B + v := by
  obtain ⟨w,hw,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c,v,hv,rfl⟩

theorem J_ann (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hx : x ∈ Cut B 2) :
    J B ≤ LinearMap.ker (μ x) := by
  intro v hv
  obtain ⟨c,w,hw,rfl⟩ := J_split hv
  rw [LinearMap.mem_ker,map_add,map_smul,comm B D x (Z B),z_cut B D hk hx,
    cut_zero B D hk hp (by decide) (by omega) (by omega) hx hw,smul_zero,add_zero]

theorem J_ker (B : Frame k m) (D : Data) (hk : 3 ≤ k) (hp : 2 ≤ D.p) :
    LinearMap.ker (law B D (P B 2)) = J B := by
  have h : J B ≤ LinearMap.ker (law B D (P B 2)) :=
    J_ann hk hp (P_mem B (by decide) le_rfl)
  let R : EndVec m := B.constr ℂ (Sum.elim
    (Sum.elim (fun i ↦ P B (i.val+1-2)) (fun i ↦ Y B (i.val+1-2))) (fun _ ↦ 0))
  let F := LinearMap.id - R.comp (law B D (P B 2))
  have hl (w) (hw : w ∈ J B) : F w ∈ J B := by
    simpa only [F,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      LinearMap.mem_ker.mp (h hw),map_zero,sub_zero] using hw
  have hr : ⊤ ≤ (J B).comap F := by
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨(i|i)|⟨⟩,rfl⟩ <;> rw [SetLike.mem_coe,Submodule.mem_comap]
    · rw [← P_fin]
      by_cases hi : k-1 ≤ i.val+1
      · exact hl _ (Submodule.mem_sup_right (P_mem B (by omega) hi))
      have hR : R (P B (2+(i.val+1))) = P B (i.val+1) := by
        rw [P,dif_pos ⟨by omega,by omega⟩]
        simp only [R,Basis.constr_basis,Sum.elim_inl]
        rw [show 2+(i.val+1)-1+1-2=i.val+1 by omega]
      simp only [F,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        pp B D (by decide : 0 < 2) (by omega : 0 < i.val+1),hR,sub_self,Submodule.zero_mem]
    · rw [← Y_fin]
      by_cases hi : k-1 ≤ i.val+1
      · exact hl _ (Submodule.mem_sup_right (Y_mem B (by omega) hi))
      have hR : R (Y B (2+(i.val+1))) = Y B (i.val+1) := by
        rw [Y,dif_pos ⟨by omega,by omega⟩]
        simp only [R,Basis.constr_basis,Sum.elim_inl,Sum.elim_inr]
        rw [show 2+(i.val+1)-1+1-2=i.val+1 by omega]
      simp only [F,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        py B D (by decide : 0 < 2) (by omega : 0 < i.val+1),hR,sub_self,Submodule.zero_mem]
    exact hl _ (Z_mem B)
  refine le_antisymm ?_ h
  intro v hv
  have hh : F v ∈ J B := hr Submodule.mem_top
  simpa only [F,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    LinearMap.mem_ker.mp hv,map_zero,sub_zero] using hh

theorem lift_Z {E : Data} (hk : 3 ≤ k) (hD : Valid k D) (hE : Valid k E) :
    ∃ f : Law m → Vec m, PolyVector f ∧ f (law B E) = Z B ∧
      ∀ w (g : Vec m ≃ₗ[ℂ] Vec m), (∀ u v, g (μ u v) = w (g u) (g v)) →
        ∃ v ∈ J B, g v = f w := by
  apply lift_vector _ _ _ (P B 1) 1 _ _ (Z_mem B)
  · rw [powers B D hk hD.1]
    exact fun _ h ↦ J_ann hk hD.1 h
  change LinearMap.ker (law B E (law B E (P B 1) (P B 1))) = J B
  rw [pp B E (by decide) (by decide),J_ker B E hk hE.1]

end FiniteHilbert.Ten
