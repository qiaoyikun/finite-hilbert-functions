import FiniteHilbert.MatrixLetters

/-!
# Parameters of a matrix close to a scalar

If T-tI has rank s, record the image plane, s coordinates for each
image of a basis vector, and the scalar t. This uses 2ns-s²+1 entries.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Flow

variable {n : ℕ}

theorem vector_entries (W : Submodule ℂ (Vec n))
    (v : Fin n → Vec n) (hv : ∀ i, v i ∈ W) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ finrank ℂ W * (n - finrank ℂ W) + n * finrank ℂ W ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → ∀ i, σ ∘ v i = v i := by
  obtain ⟨Z,hz,hc,hf⟩ := plane_entries W
  obtain ⟨j,e,he⟩ := projections (V := ↥W) (ι := Fin n) W.subtype W.subtype_injective
  let y := fun p : Fin n × Fin (finrank ℂ W) ↦ v p.1 (j p.2)
  refine ⟨Z ∪ Set.range y,hz.union (Set.finite_range _),?_,?_⟩
  · refine (Set.ncard_union_le _ _).trans (Nat.add_le_add hc ?_)
    simpa only [Fintype.card_prod,Fintype.card_fin] using range_size y
  intro σ hσ i
  have h := hf σ (fun z h ↦ hσ z (.inl h)) _ (hv i)
  have hx : e ⟨σ ∘ v i,h⟩ = e ⟨v i,hv i⟩ := by
    funext l
    rw [he,he]
    exact hσ _ (.inr ⟨(i,l),rfl⟩)
  exact congrArg Subtype.val (e.injective hx)

theorem rank_cost (k : Subfield ℂ) (T : Square n) (t : ℂ) :
    let s := finrank ℂ (LinearMap.range (letters T - t • 1))
    trSize k (entries T) ≤ s*(n-s) + n*s + 1 := by
  let A := letters T - t • 1
  obtain ⟨Z,hz,hc,hf⟩ := vector_entries (LinearMap.range A) (fun i ↦ A (basisVector i))
    (fun i ↦ ⟨_,rfl⟩)
  let K := fieldOf k (insert t Z)
  have hs : entries T ⊆ K := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have ht := hσ.1 t (subset_fieldOf k (insert t Z) (Set.mem_insert t Z))
    have he := congrFun (hf σ (fun z h ↦ hσ.1 z (subset_fieldOf k _ (Set.mem_insert_of_mem _ h))) i) j
    simp only [Function.comp_apply,A,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      letters_basis,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,ht] at he
    simp only [basisVector,Pi.single_apply] at he
    change σ (T i j) = T i j
    split at he <;> simpa using he
  exact (trSize_le_of_subset k (hz.insert t) hs).trans ((trSize_le k (hz.insert t)).trans
    ((Set.ncard_insert_le t Z).trans (Nat.add_le_add_right hc 1)))

theorem eigenspace_cost (k : Subfield ℂ) (T : Square n) (t : ℂ) :
    trSize k (entries T) + finrank ℂ ((letters T).eigenspace t)^2 ≤ n^2 + 1 := by
  rw [Module.End.eigenspace_def]
  have he := (letters T - t • 1).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at he
  have hb := rank_cost k T t
  dsimp only at hb
  rw [Nat.sub_eq_of_eq_add' he.symm] at hb
  nlinarith only [hb,congrArg (fun x : ℕ ↦ x^2) he,congrArg
    (fun x ↦ x * finrank ℂ (LinearMap.range (letters T - t • 1))) he]

end FiniteHilbert.Terminal.Flow
