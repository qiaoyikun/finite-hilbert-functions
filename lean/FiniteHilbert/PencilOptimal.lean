import FiniteHilbert.PencilSample
import FiniteHilbert.SignedElementary

/-! Minimum tests with and without the six exceptional constants. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.BinaryPencil.Sample
open Vertex
variable {S : Set (Classes H)} {n : ℕ}

def labelsFor : ℕ → List Label
  | 0 => []
  | 1 => chain
  | 2 => base
  | m + 3 => sample (m+2)

def sizeFor : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 6
  | m + 3 => m+8

theorem lengths (n : ℕ) : (labelsFor n).Nodup ∧ (labelsFor n).length = sizeFor n := by
  match n with
  | 0 | 1 | 2 => decide
  | m + 3 => exact ⟨nodup _,by simp [labelsFor,sizeFor,sample,base]⟩

theorem optimal (n : ℕ) :
    let S := points (labelsFor n)
    S.Finite ∧ IsLowerSet S ∧ Tests S n ∧ S.ncard = sizeFor n ∧
      ∀ T : Set (Classes H), T.Finite → Tests T n → sizeFor n ≤ T.ncard := by
  obtain ⟨hf,hs⟩ := size (lengths n).1
  refine ⟨hf,?_,?_,hs.trans (lengths n).2,?_⟩
  · match n with
    | 0 => intro x y _ hx; simp [labelsFor,points] at hx
    | 1 => exact chain_closed
    | 2 => exact sample_closed 0
    | m+3 => exact sample_closed _
  · match n with
    | 0 => exact tests_zero _
    | 1 => exact chain_tests
    | 2 => exact tests_two_iff.mpr (contains 0)
    | m+3 =>
      apply (tests_many_iff hf (by omega)).mpr
      exact ⟨contains _,by rw [hs,(lengths _).2,sizeFor]⟩
  intro T hT ht
  match n with
  | 0 => exact Nat.zero_le _
  | 1 => exact minimum_one hT ht
  | 2 =>
    have he := tests_two_iff.mp ht
    rw [← labelled_six] at he
    exact labelled_count.symm.trans_le (Set.ncard_le_ncard he hT)
  | m+3 => exact ((tests_many_iff hT (by omega)).mp ht).2

theorem named (m : ℕ) :
    let S := points (sample m)
    S.Finite ∧ IsLowerSet S ∧ S.ncard = m + 6 ∧
      ∀ {α : Type*} [Finite α] (t : α → BinaryForms.subdiagram S),
      Set.range (Subtype.val ∘ t) = diagram '' six →
      ∀ n, (∀ p : language.Formula α, depth p ≤ n →
        (p.Realize (Subtype.val ∘ t) ↔ p.Realize t)) ↔ n ≤ m := by
  obtain ⟨hf,hs⟩ := sample_size m
  refine ⟨hf,sample_closed m,hs,?_⟩
  intro α _ t ht n
  rw [named_test t hf ht,hs,Nat.add_le_add_iff_right]

theorem integral (ls : List Label) (a : Classes H) (ha : a ∈ points ls) :
    ∃ l ∈ ls, l.table.sparse.Represents a := by
  obtain ⟨l,hl,rfl⟩ := ha
  exact ⟨l,hl,l.correct.sparse⟩

end FiniteHilbert.BinaryPencil.Sample
