import FiniteHilbert.AffineSizes

/-!
# Constructible listings of the points of a finite fibre

A list is exhaustive if it consists of distinct points of the fibre
and the fibre has at most as many points as the list.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Uniform

variable {ι κ α : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}
  {n : ℕ}

theorem range_count {A : Type} {v : Fin n → A} (hi : Function.Injective v) :
    (Set.range v).ncard = n := by
  rw [← Set.image_univ,Set.ncard_image_of_injective _ hi,Set.ncard_univ,Nat.card_fin]

theorem exists_listing {A : Type} {S : Set A} (hs : S.Finite) :
    ∃ v : Fin S.ncard → A, Function.Injective v ∧ Set.range v = S := by
  letI := hs.fintype
  let e := Fintype.equivFinOfCardEq (show Fintype.card S = S.ncard from
    (Nat.card_eq_fintype_card (α := S)).symm)
  exact ⟨Subtype.val ∘ e.symm,Subtype.val_injective.comp e.symm.injective,
    (e.symm.surjective.range_comp _).trans Subtype.range_val⟩

theorem listing (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (x : (α → ℂ) → ι → ℂ) (v : (α → ℂ) → Fin n → κ → ℂ)
    (hx : ∀ i, PolyOn id (fun z ↦ x z i))
    (hv : ∀ i j, PolyOn id (fun z ↦ v z i j)) :
    ConstructibleSet {z | Function.Injective (v z) ∧ Set.range (v z) = R (x z)} := by
  have he (i j : Fin n) : ConstructibleSet {z | v z i = v z j → i = j} := by
    by_cases hij : i = j
    · simpa only [hij,imp_true_iff,Set.setOf_true] using (constructible_univ (ι := α))
    simp only [hij,imp_false]
    exact (pull (diagonal κ) (fun z ↦ v z j) (fun z ↦ v z i) (hv j) (hv i)).compl
  have hm (i) := pull h x (fun z ↦ v z i) hx (hv i)
  have hn := (at_most h hf n).preimage (f := x) hx
  convert ((constructible_iInter (fun i ↦ constructible_iInter (he i))).inter
    ((constructible_iInter hm).inter hn)) using 1
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage]
  constructor
  · rintro ⟨hi,hr⟩
    rw [← hr,range_count hi]
    exact ⟨fun _ _ ↦ @hi _ _,Set.mem_range_self,le_rfl⟩
  rintro ⟨hi,hm,hn⟩
  have hu : Function.Injective (v z) := fun _ _ ↦ hi _ _
  exact ⟨hu,Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hm)
    (hn.trans_eq (range_count hu).symm) (hf _)⟩

end FiniteHilbert.Uniform
