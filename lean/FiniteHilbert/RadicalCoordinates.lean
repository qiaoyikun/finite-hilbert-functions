import FiniteHilbert.SelectGenerators
import FiniteHilbert.ConjugateDegree
import FiniteHilbert.FormUpper

/-!
# A radical table over the original coefficient field

For any defining unital table, take radical parts and select a basis.
No compatibility of the given unit coordinates with that basis is assumed.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Descent
namespace FiniteHilbert.Parameters

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} {a : Classes H} {d : ℕ} {k : Subfield ℂ}

theorem transported_coord (B : Basis (Fin d) ℂ (Vec d)) (β : Law d) (i j l : Fin d) :
    lawCoordinates (FiniteHilbert.transport B.equivFun β) (i,j,l) = B.repr (β (B i) (B j)) l := by
  have he (r : Fin d) : B.equivFun.symm (basisVector r) = B r := by
    apply B.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext s
    by_cases h : r = s
    · subst s
      simp [Basis.equivFun_self,basisVector]
    simp [Basis.equivFun_self,basisVector,h,Pi.single_eq_of_ne (Ne.symm h)]
  change B.equivFun (β (B.equivFun.symm (basisVector i)) (B.equivFun.symm (basisVector j))) l = _
  rw [he,he,Basis.equivFun_apply]

theorem fixed_coordinate {A : LocalModel} {β : Law d} (F : RadicalFrame A β)
    (B : Basis (Fin d) ℂ (Vec d)) (σ : ℂ ≃+* ℂ)
    (e : A.carrier ≃ₛₗ[(σ : ℂ →+* ℂ)] A.carrier)
    (hb : ∀ i, e (F.f (B i)) = F.f (B i)) {v : Vec d} (hv : e (F.f v) = F.f v)
    (l : Fin d) : σ (B.repr v l) = B.repr v l := by
  let c := fun i ↦ σ (B.repr v i)
  have he : (∑ i, c i • B i) = v := by
    apply F.inj
    calc
      _ = e (F.f (∑ i, B.repr v i • B i)) := by
        simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,hb]
        rfl
      _ = _ := by rw [B.sum_repr,hv]
  exact (congrFun (B.repr_sum_self c) l).symm.trans (congrArg (fun x ↦ B.repr x l) he)

theorem radical_basis_of_form {R : Type} [CommRing R] [Algebra R ℂ] (ha : HasForm R a)
    (hk : ∀ r, algebraMap R ℂ r ∈ k) :
    ∃ B : Basis (Fin (radicalDim H)) ℂ (Vec (radicalDim H)),
      ∀ i j l, B.repr ((rep a).val (B i) (B j)) l ∈ k := by
  obtain ⟨t,C,hC⟩ := ha.record
  obtain ⟨F⟩ := RadicalFrame.nonempty (rep_models a)
  have hs : Submodule.span ℂ (Set.range (F.coord ∘ C)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,C.span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr fun v ↦ ⟨_,F.coord_f v⟩
  have hd : finrank ℂ (Vec (radicalDim H)) = radicalDim H := by simp [Vec]
  obtain ⟨j,B,hB⟩ := Presentation.select_basis _ hs hd
  refine ⟨B,fun r s l ↦ fixed_iff_mem.mp fun σ hσ ↦ ?_⟩
  have hm := twistOn_mul σ C (fun i j l ↦ algebraMap R ℂ (t.2 i j l)) hC
    (fun i j l ↦ hσ.1 _ (hk _))
  have hb (i) : twistOn σ C (F.f (B i)) = F.f (B i) := by
    rw [hB]
    exact radPart_fixed σ F _ hm (twistOn_basis σ C (j i))
  exact fixed_coordinate F B σ _ hb (by rw [F.mul,hm,hb,hb]) l

theorem form_iff_radical_table :
    HasForm k a ↔ ∃ x ∈ tablesOf a, Set.range x ⊆ k := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := radical_basis_of_form (k := k) h (fun r ↦ r.property)
    rw [tablesOf_eq]
    refine ⟨_,⟨_,transport_mem B.equivFun _,rfl⟩,?_⟩
    rintro _ ⟨⟨i,j,l⟩,rfl⟩
    rw [transported_coord]
    exact hB i j l
  exact fun ⟨_,hx,hk⟩ ↦ form_of_table hx hk

end FiniteHilbert.Parameters
