import FiniteHilbert.RadicalProjection
import FiniteHilbert.ChosenProjection

/-!
# Minimal generators chosen from a spanning family
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

theorem select_basis {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι] {n : ℕ}
    (v : ι → V) (hv : Submodule.span ℂ (Set.range v) = ⊤) (hd : finrank ℂ V = n) :
    ∃ (j : Fin n → ι) (B : Basis (Fin n) ℂ V), ∀ i, B i = v (j i) := by
  classical
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℂ v
  rw [hv] at hs
  let B := Basis.mk hi hs.ge
  haveI : Finite κ := Finite.of_injective _ ha
  letI := Fintype.ofFinite κ
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis B).symm.trans hd)
  exact ⟨a ∘ e.symm,B.reindex e,fun i ↦ by rw [Basis.reindex_apply]; exact Basis.mk_apply _ _ _⟩

theorem projection_from_basis {A : LocalModel} (ha : HasHilbert A H) {ι : Type} [Fintype ι]
    (B : Basis ι ℂ A.carrier) {d : ℕ} {β : Law d} (F : RadicalFrame A β) :
    ∃ π : Trunc H →ₐ[ℂ] A.carrier, Function.Surjective π ∧
      Ideal.map π (plusIdeal H) = maximal A ∧
      ∀ i, ∃ j, π (truncVar H i) = (radPart F (B j)).val := by
  let U := powerSpace A 1
  let Q := (powerSpace A 2).comap U.subtype
  have hu (x : A.carrier) : x ∈ U ↔ x ∈ maximal A := by
    rw [show U = Submodule.restrictScalars ℂ (maximal A) by simp [U,powerSpace]]
    rfl
  have hd : finrank ℂ (U ⧸ Q) = embDim H := ha.2.2.2 1
  let r := Q.mkQ.comp (radPart F)
  have hs : Submodule.span ℂ (Set.range (r ∘ B)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Q.mkQ_surjective.comp (radPart_onto F))
  obtain ⟨j,C,hC⟩ := select_basis (r ∘ B) hs hd
  let g := fun i ↦ radPart F (B (j i))
  obtain ⟨π,hπ,hv⟩ := exists_trunc_hom (H := H) (maximal A) ha.2.2.1
    (fun i ↦ (g i).val) (fun i ↦ (hu _).mp (g i).property)
  have hp : Function.Surjective π := by
    apply surjective_of_range_mod_sq π (maximal A) ha.2.2.1 A.sub_scalar_mem
    let R := (LinearMap.range π.toLinearMap).comap U.subtype
    have he : ⊤ ≤ R.map Q.mkQ := by
      rw [← C.span_eq,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨g i,⟨_,hv i⟩,(hC i).symm⟩
    intro a h
    let x : U := ⟨a,(hu _).mpr h⟩
    obtain ⟨y,hy,hy'⟩ := he (Submodule.mem_top (x := Q.mkQ x))
    refine ⟨y.val,hy,(hu _).mp y.property,?_⟩
    change x - y ∈ Q
    apply (Submodule.Quotient.mk_eq_zero Q).mp
    change Q.mkQ (x-y) = 0
    rw [map_sub,hy',sub_self]
  refine ⟨π,hp,?_,fun i ↦ ⟨_,hv i⟩⟩
  rw [← comap_maximal_trunc π hπ,Ideal.map_comap_of_surjective π hp]

end FiniteHilbert.Presentation
