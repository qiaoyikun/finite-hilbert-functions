import FiniteHilbert.TenIterate

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D

/-- Mixed words in degree at least i and the filtration by the order
of the pure part. -/
def Mixed (B : Frame k m) (i : ℕ) := Submodule.span ℂ (Y B '' {j | i ≤ j})
def Clean (B : Frame k m) (i : ℕ) :=
  (Mixed B 1 ⊔ Submodule.span ℂ {Z B}) ⊔ Cut B i

theorem mixed_Y (B : Frame k m) (h : i ≤ j) : Y B j ∈ Mixed B i :=
  Submodule.subset_span ⟨j,h,rfl⟩

theorem mixed_le (B : Frame k m) (hi : 0 < i) : Mixed B i ≤ Cut B i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  exact Y_mem B (hi.trans_le hj) hj

theorem mixed_anti (B : Frame k m) (h : i ≤ j) : Mixed B j ≤ Mixed B i :=
  Submodule.span_mono (Set.image_mono (fun _ hj ↦ h.trans hj))

theorem mixed_split (h : x ∈ Mixed B 1) :
    ∃ b : ℂ, ∃ u ∈ Mixed B 2, x = b • Y B 1 + u := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    change 1 ≤ j at hj
    by_cases h : j = 1
    · exact ⟨1,0,Submodule.zero_mem _,by simp [h]⟩
    exact ⟨0,_,mixed_Y B (by omega : 2 ≤ j),by simp⟩
  | zero => exact ⟨0,0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,u,hu,rfl⟩ := hx
    obtain ⟨b,v,hv,rfl⟩ := hy
    exact ⟨a+b,_,Submodule.add_mem _ hu hv,by rw [add_smul,add_add_add_comm]⟩
  | smul t x _ hx =>
    obtain ⟨a,u,hu,rfl⟩ := hx
    exact ⟨t*a,_,Submodule.smul_mem _ t hu,by rw [smul_add,smul_smul]⟩

theorem mixed_mul (hp : 2 ≤ D.p) (hi : 0 < i) (hj : 0 < j)
    (hx : x ∈ Mixed B i) (hy : y ∈ Mixed B j) :
    μ x y ∈ Cut B (i-1+(j-1)+D.p) := by
  rw [comm]
  suffices Mixed B i ≤ (Cut B (i-1+(j-1)+D.p)).comap (μ y) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,comm]
  suffices Mixed B j ≤ (Cut B (i-1+(j-1)+D.p)).comap (μ (Y B a)) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change i ≤ a at ha
  change j ≤ b at hb
  rw [SetLike.mem_coe,Submodule.mem_comap,yy B D hp (by omega) (by omega),square]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (P_mem _ (by omega) (by omega)))
    (Submodule.smul_mem _ _ (P_mem _ (by omega) (by omega)))

theorem clean_one (B : Frame k m) (x : Vec m) : x ∈ Clean B 1 :=
  Submodule.mem_sup_right (by rw [cut_one];exact Submodule.mem_top)

theorem clean_Y (B : Frame k m) (i : ℕ) (hj : 0 < j) : Y B j ∈ Clean B i :=
  Submodule.mem_sup_left (Submodule.mem_sup_left (mixed_Y B hj))

theorem clean_z (B : Frame k m) (i : ℕ) : Z B ∈ Clean B i :=
  Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

theorem clean_split (h : x ∈ Clean B i) :
    ∃ b c : ℂ, ∃ u ∈ Mixed B 2, ∃ v ∈ Cut B i, x = (b • Y B 1+u) + c • Z B + v := by
  obtain ⟨w,hw,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨r,hr,p,hp,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hp
  obtain ⟨b,u,hu,rfl⟩ := mixed_split hr
  exact ⟨b,c,u,hu,v,hv,rfl⟩

theorem clean_remainder (a : Pair) (i : ℕ) (h : Lead B i x a) :
    x - a.1 • P B i ∈ Clean B (i+1) := by
  obtain ⟨c,u,hu,hc,rfl⟩ := h
  by_cases hi : 0 < i
  · rw [V,add_sub_right_comm,add_sub_right_comm,add_sub_cancel_left]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (clean_Y B _ hi))
      (Submodule.smul_mem _ _ (clean_z B _))) (Submodule.mem_sup_right hu)
  rw [show i = 0 by omega]
  exact clean_one _ _

theorem side_lead (b c : ℂ) (hu : x ∈ Mixed B 2) :
    Lead B 1 (b • Y B 1 + x + c • Z B) (0,b) := by
  exact ⟨c,x,mixed_le B (by decide) hu,by simp,by simp [V,add_right_comm]⟩

theorem side_square (hk : 3 ≤ k) (hD : Valid k D) (b c : ℂ) (hu : x ∈ Mixed B 2) :
    μ (b • Y B 1 + x + c • Z B) (b • Y B 1 + x + c • Z B) ∈ Cut B D.p := by
  let v := b • Y B 1 + x
  have hv : v ∈ Mixed B 1 := Submodule.add_mem _
    (Submodule.smul_mem _ _ (mixed_Y B le_rfl)) (mixed_anti B (by omega) hu)
  have hh : μ v v ∈ Cut B D.p := by
    simpa only [Nat.sub_self,Nat.zero_add] using mixed_mul hD.1 (by decide) (by decide) hv hv
  have hz (w) : μ (c • Z B) w ∈ Cut B D.p := by
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (cut_anti B hD.2.1 (zz_lead B D hk _))
  change μ (v + c • Z B) (v + c • Z B) ∈ _
  rw [map_add μ,LinearMap.add_apply,map_add,comm B D v (c • Z B)]
  exact Submodule.add_mem _ (Submodule.add_mem _ hh (hz _)) (hz _)

theorem clean_square (hk : 3 ≤ k) (hD : Valid k D) (hi : 2 ≤ i)
    (hx : x ∈ Clean B i) :
    μ x x ∈ Cut B (min D.p (i+1)) := by
  obtain ⟨b,c,u,hu,v,hv,rfl⟩ := clean_split hx
  let w := b • Y B 1 + u + c • Z B
  have hs (y) := cut_anti B (min_le_right D.p (i+1)) (rise B D hk hD.1 (by omega) hv y)
  change μ (w+v) (w+v) ∈ _
  rw [map_add μ,LinearMap.add_apply,map_add,comm B D v (w+v)]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (cut_anti B (min_le_left _ _) (side_square hk hD b c hu)) (hs _)) (hs _)

theorem clean_data (hk : 3 ≤ k) (hD : Valid k D) (hi : 2 ≤ i) (hp : i+2 ≤ D.p)
    (hx : x ∈ Clean B i) :
    ∃ a b : ℂ, x - a • P B i ∈ Clean B (i+1) ∧
      Lead B 1 x (0,b) ∧ Lead B (i+1) (μ x x) (0,2*a*b) := by
  obtain ⟨b,c,u,hu,v,hv,rfl⟩ := clean_split hx
  let w := b • Y B 1 + u + c • Z B
  have hw := side_lead b c hu
  obtain ⟨p,hl⟩ := Lead.of_cut hi hv
  have hx := hw.add_high (cut_anti B hi hv)
  refine ⟨p.1,b,?_,hx,?_⟩
  · rw [add_sub_assoc]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (clean_Y B _ (by decide : 0 < 1)))
        (Submodule.mem_sup_left (Submodule.mem_sup_left (mixed_anti B (by decide) hu))))
      (Submodule.smul_mem _ _ (clean_z B _))) (clean_remainder p i hl)
  have hq : D.quad = 0 := by simp [Data.quad,show D.p ≠ 2 by omega]
  have hh : μ w w ∈ Cut B (i+1+1) := cut_anti B hp (side_square hk hD b c hu)
  have ht := ((Lead.mul D hk hD.1 (by omega : 0 < i) hw hl).add
    (Lead.mul D hk hD.1 (by omega : 0 < i) hx hl)).add_high hh
  change Lead B (i+1) (μ (w+v) (w+v)) _
  rw [map_add μ,LinearMap.add_apply,map_add,comm B D v (w+v),add_assoc,add_comm (μ w w)]
  convert ht using 1
  ext <;> simp [star,hq]
  ring

end FiniteHilbert.Ten
