import FiniteHilbert.OnePair

/-!
# Projection on a missing pair

Over a maximal family with 2 dim U + 2 ≤ dim V, the image of
the shifted operator has at most one coordinate along each pair.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}
variable [FiniteDimensional ℂ V] {L S : Submodule ℂ V}

theorem zero_shift {P : Submodule ℂ V} (hp : finrank ℂ P < finrank ℂ V)
    (hr : LinearMap.range A ≤ P) (ht : LinearMap.range (A - t • 1) ≤ P) :
    t = 0 := by
  obtain ⟨x,hx⟩ := outside P hp
  by_contra hne
  have he : A x - t • x ∈ P := ht (LinearMap.mem_range_self _ x)
  exact hx ((P.smul_mem_iff hne).mp
    (by simpa using P.sub_mem (hr (LinearMap.mem_range_self A x)) he))

theorem outside_image (A : Module.End ℂ V) (hs : finrank ℂ S < finrank ℂ V)
    (hr : ¬ LinearMap.range A ≤ L) : ∃ z, z ∉ S ∧ A z ∉ L := by
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := SetLike.not_le_iff_exists.mp hr
  by_cases he : v ∈ S
  · obtain ⟨x,hx⟩ := outside S hs
    by_cases hm : A x ∈ L
    · refine ⟨x+v,fun ha ↦ hx ?_,fun ha ↦ hv ?_⟩
      · simpa using S.sub_mem ha he
      simpa using L.sub_mem ha hm
    exact ⟨x,hx,hm⟩
  exact ⟨v,he,hv⟩

theorem Moves.one_coordinate (h : Moves A U)
    (hd : 2 * finrank ℂ U + 2 ≤ finrank ℂ V)
    (hm : ¬ HasPlane A (finrank ℂ U + 1)) (ha : LinearMap.range A ≤ U ⊔ U.map A)
    (hl : L ≤ U) (hL : finrank ℂ L + 1 = finrank ℂ U) :
    ∃ f : Dual ℂ V, ∀ v ∈ LinearMap.range A, f v = 0 → v ∈ L ⊔ L.map A := by
  let R := L ⊔ L.map A
  let S := U ⊔ U.map A
  by_cases he : LinearMap.range A ≤ R
  · exact ⟨0,fun _ hv _ ↦ he hv⟩
  have hs : finrank ℂ S = 2 * finrank ℂ U := h.union_rank
  obtain ⟨z,hz,haz⟩ := outside_image A (S := S) (by omega) he
  have hrs : R ≤ S := sup_le_sup hl (Submodule.map_mono hl)
  have hza : A z ∈ S := ha (LinearMap.mem_range_self A z)
  have hml : Moves A L := fun x hx hx' ↦ h x (hl hx) (hl hx')
  have hr := replace_pair hml hrs hz hza haz
  let Z := Submodule.span ℂ {z}
  let W := L ⊔ Z
  have hw : finrank ℂ W = finrank ℂ U := (add_dimension
    (U := L) (x := z) fun hx ↦ hz (hrs ((show L ≤ R from le_sup_left) hx))).trans hL
  have hm' : Moves A W := hr
  obtain ⟨t,ht⟩ := hm'.maximal (by omega) (by rwa [hw])
  let P := R ⊔ Submodule.span ℂ {A z}
  have hp : P ≤ S := sup_le hrs ((Submodule.span_singleton_le_iff_mem _ _).mpr hza)
  have hwp : W ⊔ W.map A = P ⊔ Z := by
    dsimp only [W,P,R,Z]
    rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    ac_rfl
  rw [hwp] at ht
  have ht0 : t = 0 := zero_shift (P := S ⊔ Z) (A := A)
    (by rw [show finrank ℂ (S ⊔ Z : Submodule ℂ V) = _ from add_dimension hz]; omega)
    (ha.trans le_sup_left) (ht.trans (sup_le_sup_right hp Z))
  rw [ht0,zero_smul,sub_zero] at ht
  obtain ⟨f,hf,hfr⟩ := Submodule.exists_le_ker_of_notMem haz
  refine ⟨f,fun v hv he ↦ ?_⟩
  have hv' : v ∈ P := last_line hp hz (ha hv) (ht hv)
  exact last_line hfr hf he hv'

end FiniteHilbert.Terminal.Cubic
