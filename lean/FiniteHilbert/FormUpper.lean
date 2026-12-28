import FiniteHilbert.FormLower

/-!
# Descending the full algebra from a radical law

Appending the unit to a radical basis only adds coefficients zero and
one. Thus any subfield containing the radical coordinates defines the
unital algebra. This is the upper bound on parameters of definition.
-/

noncomputable section
open HilbertModality FiniteHilbert.Descent
namespace FiniteHilbert.Parameters

variable {d : ℕ} {A : LocalModel} {β γ : Law d} {K : Subfield ℂ}

theorem change_model (h : ModelsLaw A β) (ho : γ ∈ lawOrbit β) : ModelsLaw A γ := by
  obtain ⟨f,hi,hr,hm⟩ := h
  obtain ⟨g,hg⟩ := ho
  refine ⟨f.comp g.symm.toLinearMap,hi.comp g.symm.injective,?_,?_⟩
  · rw [LinearMap.range_comp,g.symm.range,Submodule.map_top,hr]
  intro x y
  obtain ⟨u,rfl⟩ := g.surjective x
  obtain ⟨v,rfl⟩ := g.surjective y
  rw [← hg]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,hm]

theorem unital_coordinates (h : ModelsLaw A β) (hk : Set.range (lawCoordinates β) ⊆ K) :
    ∃ B : Basis (Unit ⊕ Fin d) ℂ A.carrier, coefficients B ⊆ K := by
  obtain ⟨F⟩ := RadicalFrame.nonempty h
  let B := ((Basis.singleton Unit ℂ).prod (Pi.basisFun ℂ (Fin d))).map F.split
  have hu : B (.inl ()) = 1 := by
    simp only [B,Basis.map_apply,Basis.prod_apply,Sum.elim_inl,Function.comp_apply,
      LinearMap.inl_apply,Basis.singleton_apply]
    change algebraMap ℂ A.carrier 1 + F.f 0 = _
    rw [map_one,map_zero,add_zero]
  have hf (i : Fin d) : B (.inr i) = F.f (basisVector i) := by
    simp only [B,Basis.map_apply,Basis.prod_apply,Sum.elim_inr,Function.comp_apply,
      LinearMap.inr_apply,Pi.basisFun_apply]
    change algebraMap ℂ A.carrier 0 + F.f (basisVector i) = _
    rw [map_zero,zero_add]
  have hb (i j) : B.repr (B i) j ∈ K := by
    rw [B.repr_self_apply]
    split
    · exact K.one_mem
    exact K.zero_mem
  refine ⟨B,?_⟩
  rintro _ (⟨l,rfl⟩|⟨⟨i,j,l⟩,rfl⟩)
  · rw [← hu]
    exact hb _ _
  change B.repr (B i * B j) l ∈ K
  rcases i with ⟨⟩|i
  · rw [hu,one_mul]
    exact hb _ _
  rcases j with ⟨⟩|j
  · rw [hu,mul_one]
    exact hb _ _
  let v := β (basisVector i) (basisVector j)
  let c : Unit ⊕ Fin d → ℂ := Sum.elim (fun _ ↦ 0) v
  have he : F.f v = ∑ s, c s • B s := by
    rw [Fintype.sum_sum_type]
    simp only [c,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,zero_add,hf,
      ← map_smul,← map_sum,sum_basis]
  rw [hf,hf,← F.mul]
  change B.repr (F.f v) l ∈ K
  rw [he,congrFun (B.repr_sum_self c) l]
  rcases l with ⟨⟩|l
  · exact K.zero_mem
  exact hk ⟨(i,j,l),rfl⟩

variable {H : HF} {a : Classes H} {x : LawIndex (radicalDim H) → ℂ}

theorem form_of_table (hx : x ∈ tablesOf a) (hk : Set.range x ⊆ K) : HasForm K a := by
  rw [tablesOf_eq] at hx
  obtain ⟨γ,hγ,rfl⟩ := hx
  obtain ⟨B,hB⟩ := unital_coordinates (change_model (rep_models a) hγ) hk
  obtain ⟨R,_,_,⟨C⟩,e⟩ := descend_basis B K hB
  exact ⟨R,inferInstance,inferInstance,_,⟨C.reindex (Fintype.equivFin _)⟩,e⟩

theorem count_le_table (k : Subfield ℂ) (hx : x ∈ tablesOf a) :
    count k a ≤ trSize k (Set.range x) :=
  count_le_rank k a (Set.finite_range x) fun _ ↦ form_of_table hx

theorem Section.count_eq {S T : Set (LawIndex (radicalDim H) → ℂ)}
    (ht : Section K (rel _) S T) (hx : x ∈ T) (ha : x ∈ tablesOf a) :
    count K a = trSize K (Set.range x) :=
  le_antisymm (count_le_table K ha) (ht.count_lower hx ha)

end FiniteHilbert.Parameters
