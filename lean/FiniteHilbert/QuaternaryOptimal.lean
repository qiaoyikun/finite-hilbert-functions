import FiniteHilbert.QuaternarySamples
import FiniteHilbert.QuaternaryDepth

/-! Optimal finite samples with and without the lower-set constraint. -/
open HilbertModality FiniteHilbert.Calculator FiniteHilbert.Diagrams
open FiniteHilbert.Terminal
open FiniteHilbert.BinaryForms (subdiagram)
namespace FiniteHilbert.Segre.Four.Sample

def labelsFor (lower : Bool) : ℕ → List Label
  | 0 => []
  | 1 => if lower then cone else thin
  | m + 2 => sample (m+1)

def sizeFor (lower : Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => if lower then 17 else 11
  | m + 2 => m + 22

theorem lengths (b : Bool) (n : ℕ) : (labelsFor b n).Nodup ∧
    (labelsFor b n).length = sizeFor b n := by
  match n with
  | 0 => exact ⟨List.nodup_nil,rfl⟩
  | 1 => cases b; exact thin_spec; exact cone_spec
  | m + 2 => exact sample_spec (m+1)

variable {H : HF} (P : Panel H) {S : Set (Classes H)}

theorem sample_size (m : ℕ) : (realize P (sample m)).Finite ∧
    (realize P (sample m)).ncard = m + 21 :=
  ⟨(size P (sample_spec m).1).1,(size P (sample_spec m).1).2.trans (sample_spec m).2⟩

theorem sample_closed (m : ℕ) : IsLowerSet (realize P (sample m)) := by
  apply Shape.sample_lower
  rw [P.irregular]
  exact contains P m

theorem optimal (lower : Bool) (n : ℕ) :
    let T := realize P (labelsFor lower n)
    T.Finite ∧ Tests T n ∧ (lower = true → IsLowerSet T) ∧ T.ncard = sizeFor lower n ∧
      ∀ U : Set (Classes H), U.Finite → Tests U n → (lower = true → IsLowerSet U) →
        sizeFor lower n ≤ U.ncard := by
  obtain ⟨hf,hc⟩ := size P (lengths lower n).1
  refine ⟨hf,?_,?_,hc.trans (lengths lower n).2,?_⟩
  · match n with
    | 0 => exact tests_zero _
    | 1 =>
      cases lower
      · rw [labelsFor,if_neg (by decide),thin_eq]
        exact P.thin_optimal.2.1
      rw [labelsFor,if_pos rfl,cone_eq,P.one_lower_iff (isLowerSet_Iic _)]
      exact Or.inr ⟨Label.parameter ⟨some ((0 : ℕ) : ℚ),by norm_num⟩,Set.mem_Iic.mpr le_rfl⟩
    | m + 2 =>
      rw [labelsFor]
      exact (P.tests_iff (sample_size P _).1 (by omega)).mpr
        ⟨contains P _,(sample_size P _).2.ge⟩
  · rintro rfl
    match n with
    | 0 => intro x y _ h; simp [realize,labelsFor] at h
    | 1 =>
      rw [labelsFor,if_pos rfl,cone_eq]
      exact isLowerSet_Iic _
    | m + 2 => exact sample_closed P _
  intro U hu ht hl
  match n with
  | 0 => exact Nat.zero_le _
  | 1 =>
    cases lower
    · exact P.one_bound hu ht
    exact (P.minimal_lower (hl rfl) hu ht).1
  | m + 2 => exact P.lower_bound ht (by omega) hu

theorem named (m : ℕ) :
    let T := realize P (sample m)
    T.Finite ∧ IsLowerSet T ∧ P.fixedSet ⊆ T ∧ T.ncard = m + 21 ∧
      ∀ {α : Type*} [Finite α] (t : α → subdiagram T),
        Set.range (Subtype.val ∘ t) = P.fixedSet →
          ∀ p : Diagrams.language.Formula α, Diagrams.depth p ≤ m →
            (p.Realize (Subtype.val ∘ t) ↔ p.Realize t) := by
  refine ⟨(sample_size P _).1,sample_closed P _,contains P _,(sample_size P _).2,?_⟩
  intro α _ t ht
  exact (P.named_test t (sample_size P _).1 ht m).mpr (sample_size P m).2.ge

end FiniteHilbert.Segre.Four.Sample
