import FiniteHilbert.FreeCoordinates

/-!
# Choosing coordinates on an intermediate plane

For U ≤ W ≤ X, first pick normalized generators of W modulo U.
Only dim W - dim U generators and dim X - dim W coordinates of
each will be needed.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Coordinates

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {U W X : Submodule ℂ V}

theorem quotient_generators (h : U ≤ W) (b : Basis (Fin (finrank ℂ W)) ℂ W) :
    ∃ j : Fin (finrank ℂ W - finrank ℂ U) → Fin (finrank ℂ W),
      ∀ x : W, ∃ c : Vec (finrank ℂ W - finrank ℂ U),
        x.val - ∑ i, c i • (b (j i)).val ∈ U := by
  let L := U.comap W.subtype
  have hl : finrank ℂ L = finrank ℂ U := by
    rw [← W.finrank_map_subtype_eq L,Submodule.map_comap_subtype,inf_eq_right.mpr h]
  have hd : finrank ℂ (↥W ⧸ L) = finrank ℂ W - finrank ℂ U := by
    have := L.finrank_quotient_add_finrank
    omega
  have hs : Submodule.span ℂ (Set.range (L.mkQ ∘ b)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr L.mkQ_surjective
  obtain ⟨j,d,he⟩ := Presentation.select_basis (L.mkQ ∘ b) hs hd
  refine ⟨j,fun x ↦ ?_⟩
  let c := fun i ↦ d.repr (L.mkQ x) i
  refine ⟨c,?_⟩
  have hv : L.mkQ x = L.mkQ (∑ i, c i • b (j i)) := by
    rw [map_sum]
    simpa only [he,Function.comp_apply,c,map_smul] using (d.sum_repr (L.mkQ x)).symm
  have hx : x - ∑ i, c i • b (j i) ∈ L := (Submodule.Quotient.eq L).mp hv
  change (x - ∑ i, c i • b (j i)).val ∈ U at hx
  simpa only [Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul] using hx

variable [Fintype ι] (F : V →ₗ[ℂ] (ι → ℂ)) (hi : Function.Injective F)

include hi in
theorem normalized_basis (W : Submodule ℂ V) :
    ∃ (b : Basis (Fin (finrank ℂ W)) ℂ W) (j : Fin (finrank ℂ W) → ι),
      (∀ i l, F (b i).val (j l) = if l = i then 1 else 0) ∧
      (∀ y : Vec (finrank ℂ W), ∃ x ∈ W, ∀ l, F x (j l) = y l) := by
  obtain ⟨j,e,he⟩ := projections (V := ↥W) (ι := ι) (F.comp W.subtype)
    (hi.comp W.subtype_injective)
  have he' (x : W) (l) : e x l = F x.val (j l) := he x l
  refine ⟨(Pi.basisFun ℂ _).map e.symm,j,fun i l ↦ ?_,fun y ↦ ?_⟩
  · rw [← he',Basis.map_apply,e.apply_symm_apply,Pi.basisFun_apply,Pi.single_apply]
  exact ⟨(e.symm y).val,(e.symm y).property,fun l ↦ by rw [← he',e.apply_symm_apply]⟩

include hi in
theorem supplement {m : ℕ} (j : Fin m → ι)
    (hs : ∀ y : Vec m, ∃ x ∈ X, ∀ l, F x (j l) = y l) :
    ∃ t : Fin (finrank ℂ X - m) → ι, ∀ x ∈ X, ∀ y ∈ X,
      (∀ l, F x (j l) = F y (j l)) → (∀ i, F x (t i) = F y (t i)) → x = y := by
  let P : ↥X →ₗ[ℂ] Vec m :=
    { toFun := fun x l ↦ F x.val (j l)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hp : Function.Surjective P := by
    intro y
    obtain ⟨x,hx,he⟩ := hs y
    exact ⟨⟨x,hx⟩,funext he⟩
  let L := LinearMap.ker P
  have hd : finrank ℂ X - m = finrank ℂ L := by
    have hh := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp,finrank_top,Module.finrank_pi,Fintype.card_fin] at hh
    exact Nat.sub_eq_of_eq_add' hh.symm
  rw [hd]
  obtain ⟨t,e,he⟩ := projections (V := ↥L) (ι := ι) (F.comp (X.subtype.comp L.subtype))
    (hi.comp (X.subtype_injective.comp L.subtype_injective))
  refine ⟨t,fun x hx y hy hj ht ↦ ?_⟩
  have hm : (⟨x,hx⟩ : X) - ⟨y,hy⟩ ∈ L := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact funext hj
  let z : L := ⟨_,hm⟩
  have hz : e z = 0 := by
    funext i
    rw [he]
    change F (x-y) (t i) = 0
    rw [map_sub,Pi.sub_apply,ht,sub_self]
  have heq : z = 0 := e.injective (hz.trans (map_zero e).symm)
  exact sub_eq_zero.mp (congrArg (fun l : L ↦ l.val.val) heq)

end FiniteHilbert.Coordinates
