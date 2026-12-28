import FiniteHilbert.QuaternaryLevels

/-! The least depth-one lower sets are precisely the seventeen-point moving ideals. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.Segre.Four

open CofiniteDiagram
open BinaryForms (subdiagram)

variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

theorem Panel.root_ideal : Set.Iic (P.labels (.core 0)) = P.fixedSet := by
  ext x
  obtain ⟨v,rfl⟩ := P.labels.surjective x
  rw [Set.mem_Iic,P.labels.le_iff_le,P.fixed_iff]
  cases v with
  | core i => exact iff_of_true ((by decide : ∀ j, Under j 0) i) ⟨i,rfl⟩
  | moving t =>
    simp only [P.labels.injective.eq_iff,reduceCtorEq,exists_false]
    exact Iff.rfl

theorem Panel.moving_ideal (s : Parameter) :
    (Set.Iic (P.labels (.moving s))).ncard = 17 := by
  have he : diagram '' Set.Iio (.moving s) = Set.Iic (discrete 1) := by
    rw [OrderIso.image_Iio]
    exact Set.ext fun _ ↦ under_one
  have hc : (Set.Iio (P.labels (.moving s))).ncard = 16 := by
    rw [← P.labels.image_Iio,Set.ncard_image_of_injective _ P.labels.injective,
      ← Set.ncard_image_of_injective _ diagram.injective,he,← Set.Nat.card_coe_set_eq,
      ← common_eq]
    exact lower_counts.1
  have hf := Set.finite_of_ncard_ne_zero (hc.trans_ne (by decide : 16 ≠ 0))
  rw [← Set.Iio_union_right,Set.union_comm,Set.singleton_union,
    Set.ncard_insert_of_notMem (Set.notMem_Iio_self) hf,hc]

theorem Panel.one_lower_iff (hs : IsLowerSet S) :
    Tests S 1 ↔ P.labels (.core 0) ∈ S ∨ ∃ t, P.labels (.moving t) ∈ S := by
  rw [P.one_iff]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := h 0
    obtain ⟨v,rfl⟩ := P.labels.surjective x
    rw [P.orbit,add_left_inj] at he
    cases v with
    | moving t => exact Or.inr ⟨t,hx⟩
    | core i =>
      have hi : i = 0 := (by decide : ∀ j, fixedDim j = 15 → j = 0) i he
      subst i
      exact Or.inl hx
  intro ht i
  rcases ht with h|⟨t,h⟩
  · refine ⟨P.labels (.core (representatives i)),hs ?_ h,?_⟩
    · exact P.labels.monotone ((by decide : ∀ j, Under j 0) _)
    rw [P.orbit]
    exact congrArg (· + offset H) (representative_dim i)
  by_cases hi : i = 0
  · subst i
    exact ⟨_,h,P.orbit _⟩
  refine ⟨P.labels (.core (representatives i)),hs ?_ h,?_⟩
  · exact P.labels.monotone ((by decide : ∀ j, j ≠ 0 → Under (representatives j) 1) _ hi)
  rw [P.orbit]
  exact congrArg (· + offset H) (representative_dim i)

include P in
theorem Panel.minimal_lower (hs : IsLowerSet S) (hf : S.Finite) (ht : Tests S 1) :
    17 ≤ S.ncard ∧ (S.ncard = 17 ↔ ∃ t, S = Set.Iic (P.labels (.moving t))) := by
  have h₁ (t : Parameter) (he : S = Set.Iic (P.labels (.moving t))) : S.ncard = 17 :=
    he.symm ▸ P.moving_ideal t
  rcases (P.one_lower_iff hs).mp ht with h|⟨t,h⟩
  · have hu : Set.Iic (P.labels (.core 0)) ⊆ S := fun _ hy ↦ hs hy h
    have hc := Set.ncard_le_ncard hu hf
    rw [P.root_ideal,P.count] at hc
    exact ⟨by omega,fun he ↦ by omega,fun ⟨t,he⟩ ↦ h₁ t he⟩
  have hu : Set.Iic (P.labels (.moving t)) ⊆ S := fun _ hy ↦ hs hy h
  have hc := Set.ncard_le_ncard hu hf
  rw [P.moving_ideal] at hc
  exact ⟨hc,fun he ↦ ⟨t,(Set.eq_of_subset_of_ncard_le hu
    (he.trans (P.moving_ideal t).symm).le hf).symm⟩,fun ⟨s,he⟩ ↦ h₁ s he⟩

end FiniteHilbert.Segre.Four
