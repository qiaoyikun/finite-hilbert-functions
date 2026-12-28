import FiniteHilbert.SeparatingProjection
import FiniteHilbert.InvariantCoordinates
import FiniteHilbert.CodeDimension

/-!
# Modality from a finite list of scalar invariants

Modality at most m is equivalent to the existence of m rational
linear combinations of the coefficients with finite fibres on the
isomorphism classes. With 2m+1 combinations they can be separated.
-/

noncomputable section
open HilbertModality FiniteHilbert.Projection
namespace FiniteHilbert.Parameters

variable {H : HF} {m : ℕ}

abbrev Rows (H : HF) (m : ℕ) := Fin m → Box (radicalDim H) → ℚ

def linearCode (H : HF) (P : Rows H m) (a : Classes H) := values P (code a)

theorem linearCode_twist (H : HF) (P : Rows H m) (σ : ℂ ≃+* ℂ) (a : Classes H) :
    linearCode H P (twistOrder σ H a) = σ ∘ linearCode H P a := by
  funext i
  simp only [linearCode,code_twist,values,Function.comp_apply,map_sum,map_mul,map_ratCast]

theorem linearCode_respects (k : Subfield ℂ) (H : HF) (P : Rows H m) :
    RespectsTwists k (linearCode H P) :=
  fun σ _ ↦ linearCode_twist H P σ

theorem linearCode_fibre (H : HF) (P : Rows H m) (y : Fin m → ℂ) :
    {x ∈ Set.range (code (H := H)) | values P x = y} =
      code '' {a | linearCode H P a = y} := by
  ext x
  exact ⟨fun ⟨⟨a,he⟩,hx⟩ ↦ ⟨a,(congrArg (values P) he).trans hx,he⟩,
    by rintro ⟨a,ha,rfl⟩; exact ⟨Set.mem_range_self a,ha⟩⟩

theorem dim_code_le (H : HF) (m : ℕ) :
    affineDim (Set.range (code (H := H))) ≤ natDim m ↔ ModalityAtMost H m := by
  rw [ModalityAtMost,← code_modality]
  rcases (Set.range (code (H := H))).eq_empty_or_nonempty with he|hn
  · rw [he,affineDim_empty]
    exact iff_of_true bot_le (by simp [natDim])
  obtain ⟨d,hd⟩ := Fibers.affine_nat hn
  rw [hd,natDim_le_natDim,natDim_le_natDim]
  omega

theorem modality_linear_iff (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∃ P : Rows H m, ∀ y, {a | linearCode H P a = y}.Finite := by
  rw [← dim_code_le,finite_projection_iff (code_range H)]
  simp only [FiniteFibres,linearCode_fibre,Set.finite_image_iff code_injective.injOn]

theorem modality_bounded_iff (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∃ (P : Rows H m) (N : ℕ), ∀ y,
      {a | linearCode H P a = y}.Finite ∧ {a | linearCode H P a = y}.ncard ≤ N := by
  rw [← dim_code_le,bounded_projection_iff (code_range H)]
  simp only [linearCode_fibre,Set.finite_image_iff code_injective.injOn,
    Set.ncard_image_of_injective _ code_injective]

theorem separating_code (h : ModalityAtMost H m) :
    ∃ P : Rows H (2*m+1), Function.Injective (linearCode H P) ∧
      ∀ (k : Subfield ℂ) a, valueField k (linearCode H P) a = moduliField k a := by
  obtain ⟨P,hP⟩ := separating_projection (code_range H) ((dim_code_le H m).mpr h)
  have hi : Function.Injective (linearCode H P) :=
    fun _ _ he ↦ code_injective (hP (Set.mem_range_self _) (Set.mem_range_self _) he)
  exact ⟨P,hi,fun k ↦ (linearCode_respects k H P).valueField_eq hi⟩


theorem linearCode_dim {P : Rows H m} (hf : ∀ y, {a | linearCode H P a = y}.Finite) :
    affineDim (Set.range (linearCode H P)) = affineDim (Set.range (code (H := H))) := by
  have h : FiniteFibres (values P) (Set.range (code (H := H))) := by
    intro y
    rw [linearCode_fibre]
    exact (hf y).image _
  rw [show linearCode H P = values P ∘ code from rfl,Set.range_comp]
  exact h.dim (values_graph P) (code_range H)

theorem linearCode_rank {P : Rows H m} (hf : ∀ y, {a | linearCode H P a = y}.Finite)
    (k : Subfield ℂ) (a : Classes H) :
    trSize k (Set.range (linearCode H P a)) = count k a :=
  (linearCode_respects k H P).rank (hf _)

/-- The very same rows compute all relative parameter counts. -/
theorem modality_by_linear_rank (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∃ P : Rows H m, ∀ (k : Subfield ℂ) (a : Classes H),
      trSize k (Set.range (linearCode H P a)) = count k a := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := (modality_linear_iff H m).mp h
    exact ⟨P,linearCode_rank hP⟩
  rintro ⟨P,hP⟩
  letI := prime_countable
  apply (atMost_of_available (available_countable ⊥ _) H).mpr
  intro a
  rw [← count_le_iff,← hP]
  refine (trSize_le _ (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans ((Set.ncard_univ _).trans (Nat.card_fin m)).le

/-- The degree of a field of definition over the field of values is
bounded uniformly in both the class and the base field. -/
theorem linearCode_descent (h : ModalityAtMost H m) :
    ∃ (P : Rows H m) (D : ℕ), ∀ (k : Subfield ℂ) (a : Classes H),
      let L := valueField k (linearCode H P) a
      ∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧
        Descent.HasForm E a ∧ Module.finrank L E ≤ D := by
  obtain ⟨P,N,hP⟩ := (modality_bounded_iff H m).mp h
  refine ⟨P,N * (lawSection (radicalDim H)).bound,fun k a ↦ ?_⟩
  obtain ⟨hf,hb⟩ := hP (linearCode H P a)
  obtain ⟨E,hd,he,hn⟩ := (linearCode_respects k H P).descent hf
  exact ⟨E,hd,he,hn.trans (Nat.mul_le_mul_right _ hb)⟩

end FiniteHilbert.Parameters
