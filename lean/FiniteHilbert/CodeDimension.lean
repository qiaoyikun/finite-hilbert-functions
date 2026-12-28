import FiniteHilbert.CodeGraph
import FiniteHilbert.BoundedDescent

/-!
# Modality as the dimension of a constructible set of coefficient tuples
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H}
variable {k : Subfield ℂ} {B : Set ℂ} {S : Set (Classes H)}

theorem FixedFamily.code_stable (h : FixedFamily k B S) : Stable k B (code '' S) := by
  rintro σ hσ _ ⟨a,ha,rfl⟩
  exact ⟨_,h σ hσ a ha,code_twist _ _⟩

theorem fixed_stratum (k : Subfield ℂ) (H : HF) (j : ℕ) :
    FixedFamily k ∅ (Moduli.stratum H j) :=
  fun _ hσ a ha ↦ (hσ.dimension a).trans ha

theorem FixedFamily.code_dimension_iff (h : FixedFamily k ∅ S)
    (hs : Constructible S) (r : ℕ) :
    natDim r ≤ affineDim (code '' S) ∧ Available k r ↔ ∃ a ∈ S, count k a = r := by
  rw [h.code_stable.dimension_iff (code_constructible_iff.mpr hs)]
  simp only [Set.exists_mem_image,code_rank]

theorem FixedFamily.code_dimension [Countable k] (h : FixedFamily k ∅ S)
    (hs : Constructible S) (r : ℕ) :
    natDim r ≤ affineDim (code '' S) ↔ ∃ a ∈ S, count k a = r := by
  rw [← h.code_dimension_iff hs, and_iff_left (available_countable k _)]

theorem code_stratum_iff (H : HF) (j r : ℕ) :
    natDim r ≤ affineDim (code '' Moduli.stratum H j) ↔
      natDim (j+r) ≤ lawDim (Xstratum H j) := by
  letI := prime_countable
  rw [(fixed_stratum ⊥ H j).code_dimension (constructible_stratum _ _),stratum_spectrum ⊥]

theorem code_modality (H : HF) (r : ℕ) :
    natDim r ≤ affineDim (Set.range (code (H := H))) ↔ ModalityAtLeast H r := by
  letI := prime_countable
  have hs : FixedFamily ⊥ ∅ (Set.univ : Set (Classes H)) := fun _ _ _ _ ↦ trivial
  rw [← Set.image_univ,hs.code_dimension (constructible_classes H),modality_iff ⊥]
  simp

theorem code_modality_exact (H : HF) (r : ℕ) :
    affineDim (Set.range (code (H := H))) = natDim r ↔ ModalityExactly H r := by
  rw [ModalityExactly,← code_modality,← code_modality]
  constructor
  · intro he
    rw [he,natDim_le_natDim,natDim_le_natDim]
    omega
  rintro ⟨hl,hu⟩
  obtain ⟨d,hd⟩ := Fibers.affine_nat (Fibers.nonempty_of_dim hl)
  rw [hd,natDim_le_natDim] at hl hu
  exact hd.trans (congrArg natDim (by omega))

/-- Strata attain every count permitted by their dimension and by the base. -/
theorem stratum_over (k : Subfield ℂ) (H : HF) (j r : ℕ) :
    natDim (j+r) ≤ lawDim (Xstratum H j) ∧ Available k r ↔
      ∃ a ∈ Moduli.stratum H j, count k a = r := by
  rw [← code_stratum_iff,(fixed_stratum k H j).code_dimension_iff (constructible_stratum _ _)]

theorem modality_over (k : Subfield ℂ) (H : HF) (r : ℕ) :
    ModalityAtLeast H r ∧ Available k r ↔ ∃ a : Classes H, count k a = r := by
  have hs : FixedFamily k ∅ (Set.univ : Set (Classes H)) := fun _ _ _ _ ↦ trivial
  rw [← code_modality,← Set.image_univ,hs.code_dimension_iff (constructible_classes H)]
  simp

theorem atMost_of_available {r : ℕ} (hav : Available k (r+1)) (H : HF) :
    ModalityAtMost H r ↔ ∀ a : Classes H, Uses k a r := by
  simp only [← count_le_iff]
  constructor
  · intro h a
    by_contra! hn
    have hm : ModalityAtLeast H (count k a) :=
      ((modality_over k H _).mpr ⟨a,rfl⟩).1
    exact h (modalityAtLeast_mono hn hm)
  intro h hr
  obtain ⟨a,ha⟩ := (modality_over k H (r+1)).mp ⟨hr,hav⟩
  exact (Nat.not_succ_le_self r) (ha.ge.trans (h a))

theorem exactly_of_available {r : ℕ} (hav : Available k (r+1)) (H : HF) :
    ModalityExactly H r ↔ IsGreatest (Set.range (count (H := H) k)) r := by
  have he : ModalityAtLeast H r ↔ ∃ a : Classes H, count k a = r := by
    rw [← modality_over k, and_iff_left (hav.mono (Nat.le_succ _))]
  rw [ModalityExactly,he,← ModalityAtMost,atMost_of_available hav]
  simp only [← count_le_iff,IsGreatest,Set.mem_range,mem_upperBounds,forall_exists_index,
    forall_apply_eq_imp_iff]

end FiniteHilbert.Parameters
