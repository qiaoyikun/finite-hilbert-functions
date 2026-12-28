import FiniteHilbert.FourthRecovery

/-! A fixed stable triple produces infinitely many distinct simple algebra classes. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

def parametersFor (E : IntermediateField k ℂ) :=
  {t : Parameter | t.val.getD 0 ∈ k ∧ slopeField k t = E}

def classesFor (E : IntermediateField k ℂ) := generic '' parametersFor E

theorem infinite_fourth (hA : Function.Injective A) (hs : StableScalars k (Set.range A)) :
    (parametersFor (adjoin k (Set.range A))).Infinite := by
  intro hf
  have hu := hf.biUnion (fun t _ ↦ fourth_finite hA t)
  have hi : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp (by infer_instance)
  apply hi.diff (exceptional_finite hA)
  apply hu.subset
  rintro x ⟨hx,hn⟩
  obtain ⟨t,ht⟩ := gives_some (fourth_injective hA (fun h ↦ hn (.inl h)))
  exact Set.mem_biUnion (fourth_recovery hA hs hx hn ht) ht

theorem ordered_triple (hc : S.ncard = 3) :
    ∃ A : Vec 3, Function.Injective A ∧ Set.range A = S := by
  have hf := Set.finite_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  letI := hf.to_subtype
  let f : S ≃ Fin 3 := Finite.equivFinOfCardEq (by rw [Set.Nat.card_coe_set_eq,hc])
  refine ⟨fun i ↦ (f.symm i).val,Subtype.val_injective.comp f.symm.injective,?_⟩
  ext z
  exact ⟨fun ⟨i,e⟩ ↦ e ▸ (f.symm i).property,fun h ↦ ⟨f ⟨z,h⟩,by simp⟩⟩

theorem infinite_parameters (hs : StableScalars k S) (hc : S.ncard = 3) :
    (parametersFor (adjoin k S)).Infinite := by
  obtain ⟨A,hA,rfl⟩ := ordered_triple hc
  exact infinite_fourth hA hs

theorem infinite_classes (hs : StableScalars k S) (hc : S.ncard = 3) :
    (classesFor (adjoin k S)).Infinite :=
  Set.Infinite.image generic_injective.injOn (infinite_parameters hs hc)

end FiniteHilbert.Segre.Four.Chart
