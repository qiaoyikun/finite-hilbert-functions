import FiniteHilbert.ProjectionGenerators
import FiniteHilbert.IntegralTable
import FiniteHilbert.WordBasis

/-! Produce an integral table by checking the products on a spanning family. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Terminal
namespace FiniteHilbert.IntegralTable

variable {H : HF} {b : Space H} {a : Classes H}
variable {ι : Type} [FinEnum ι] (m : ι → ι → Entry ι)

theorem number_of_model (B : Basis ι ℂ (Vec (radicalDim H)))
    (h : ModelsLaw a.out.val (Words.table B (fun i j ↦ eval B (m i j)))) :
    (number m).Represents a := by
  obtain ⟨g,hg⟩ := (isomorphic_iff_lawOrbit h (rep_models a)).mp ⟨AlgEquiv.refl⟩
  let C := B.map g
  let e : ι ≃ Fin (FinEnum.card ι) := FinEnum.equiv
  refine ⟨C.reindex e, ?_⟩
  intro i j
  change _ = eval (C.reindex e) (rename e (m (e.symm i) (e.symm j)))
  have he : (C.reindex e) ∘ e = g.toLinearMap ∘ B := by
    ext k : 1
    simp [C]
  simp only [eval_rename, he, Basis.reindex_apply, C, Basis.map_apply, ← hg, Words.table_apply]
  exact map_eval g.toLinearMap B _

theorem of_quotient (Q : QuotientMap b a.out.val)
    (hd : FinEnum.card ι = radicalDim H) (v : ι → a.out.val.carrier)
    (hv : ∀ i, v i ∈ maximal a.out.val)
    (hX : ∀ i, Q.π (truncVar H i) ∈ Set.range v)
    (hm : ∀ i j, v i * v j = eval v (m i j)) :
    (number m).Represents a := by
  classical
  letI : Fintype ι := Fintype.ofEquiv (Fin (FinEnum.card ι)) FinEnum.equiv.symm
  let e : ι ≃ Fin (radicalDim H) := Fintype.equivFinOfCardEq
    (FinEnum.card_eq_fintypeCard.symm.trans hd)
  let B := (Pi.basisFun ℂ (Fin (radicalDim H))).reindex e.symm
  let f := B.constr ℂ v
  have hf (i) : f (B i) = v i := Basis.constr_basis _ _ _ _
  have hs (i j) : f (eval B (m i j)) = f (B i) * f (B j) := by
    rw [map_eval,show f ∘ B = v by funext k; exact hf k,hf,hf,hm]
  apply number_of_model m B
  refine Words.models B f ?_ (by simp [a.out.property.power_rank,radicalDim]) ?_
  · have he : LinearMap.range f = Submodule.span ℂ (Set.range (f ∘ B)) := by
      rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Set.range_comp]
    apply le_antisymm
    · rw [he,Submodule.span_le,powerSpace,pow_one]
      rintro _ ⟨i,rfl⟩
      change f (B i) ∈ maximal a.out.val
      rw [hf]
      exact hv i
    apply Q.generators
    · intro i
      obtain ⟨k,hk⟩ := hX i
      exact ⟨B k,(hf k).trans hk⟩
    apply Submodule.mul_le.mp
    conv_lhs => rw [he,Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨_,hs i j⟩
  intro i j
  rw [Words.table_apply]
  exact hs i j

end FiniteHilbert.IntegralTable
