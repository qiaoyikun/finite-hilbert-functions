import FiniteHilbert.PairImage

/-!
# Simultaneous bounds for all the moving pairs

Apply the replacement argument to the coordinate hyperplanes of U.
Their images in the two copies U and A U have zero intersection.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}
variable [FiniteDimensional ℂ V] {L S : Submodule ℂ V}

theorem hyperplanes (U : Submodule ℂ V) :
    ∃ L : Fin (finrank ℂ U) → Submodule ℂ V,
      (∀ i, L i ≤ U) ∧ (∀ i, finrank ℂ (L i) + 1 = finrank ℂ U) ∧
      ∀ x ∈ U, (∀ i, x ∈ L i) → x = 0 := by
  let b := finBasis ℂ U
  let L := fun i ↦ (LinearMap.ker (b.coord i)).map U.subtype
  refine ⟨L,fun i ↦ ?_,fun i ↦ ?_,fun x hx hh ↦ ?_⟩
  · rintro _ ⟨u,_,rfl⟩
    exact u.property
  · have he : LinearMap.range (b.coord i) = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro c
      exact ⟨c • b i,by rw [map_smul,Basis.coord_apply,Basis.repr_self_apply,if_pos rfl,
        smul_eq_mul,mul_one]⟩
    dsimp only [L]
    rw [U.finrank_map_subtype_eq,add_comm]
    have hr := (b.coord i).finrank_range_add_finrank_ker
    rwa [he,finrank_top,Module.finrank_self] at hr
  · let u : U := ⟨x,hx⟩
    have he : b.repr u = 0 := by
      ext i
      obtain ⟨y,hy,hy'⟩ := hh i
      have hu : u = y := Subtype.ext hy'.symm
      rw [hu]
      exact hy
    exact congrArg Subtype.val ((map_eq_zero_iff b.repr b.repr.injective).mp he)

omit [FiniteDimensional ℂ V] in
theorem Moves.reflect (h : Moves A U)
    (hl : L ≤ U) {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (he : x + A y ∈ L ⊔ L.map A) : x ∈ L ∧ y ∈ L := by
  obtain ⟨u,hu,_,⟨v,hv,rfl⟩,he⟩ := Submodule.mem_sup.mp he
  have hi : A (y-v) = u-x := by
    rw [map_sub,sub_eq_sub_iff_add_eq_add,add_comm,he,add_comm]
  have hz := h (y-v) (U.sub_mem hy (hl hv)) (hi.symm ▸ U.sub_mem (hl hu) hx)
  rw [hz,map_zero,eq_comm,sub_eq_zero] at hi
  exact ⟨hi ▸ hu,(sub_eq_zero.mp hz).symm ▸ hv⟩

theorem Moves.small_image (h : Moves A U)
    (hd : 2 * finrank ℂ U + 2 ≤ finrank ℂ V)
    (hm : ¬ HasPlane A (finrank ℂ U + 1)) (ha : LinearMap.range A ≤ U ⊔ U.map A) :
    finrank ℂ (LinearMap.range A) ≤ finrank ℂ U := by
  obtain ⟨L,hl,hr,h0⟩ := hyperplanes U
  choose f hf using fun i ↦ h.one_coordinate hd hm ha (hl i) (hr i)
  let φ := (LinearMap.pi f).comp (LinearMap.range A).subtype
  have hi : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨v,hv⟩ he
    have he' : ∀ i, v ∈ L i ⊔ (L i).map A :=
      fun i ↦ hf i v hv (congrFun he i)
    apply Subtype.ext
    change v = 0
    obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (ha hv)
    have hxy := fun i ↦ h.reflect (hl i) hx hy (he' i)
    rw [h0 x hx (fun i ↦ (hxy i).1),h0 y hy (fun i ↦ (hxy i).2),map_zero,add_zero]
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

theorem Moves.shift_rank (h : Moves A U)
    (hd : 2 * finrank ℂ U + 2 ≤ finrank ℂ V)
    (hm : ¬ HasPlane A (finrank ℂ U + 1)) :
    ∃ t : ℂ, finrank ℂ (LinearMap.range (A - t • 1)) ≤ finrank ℂ U := by
  obtain ⟨t,ht⟩ := h.maximal hd hm
  refine ⟨t,(h.shift t).small_image hd ?_ ?_⟩
  · rintro ⟨W,hw,hW⟩
    exact hm ⟨W,hw.shift_back,hW⟩
  rwa [shift_span]

end FiniteHilbert.Terminal.Cubic
