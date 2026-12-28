import FiniteHilbert.PlaneSample

/-! Minimum unnamed tests, and tests naming the eight singular types. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.TernaryCubic.Input

open Label
variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

def labelsFor : ℕ → List Label
  | 0 => []
  | 1 => chain
  | m + 2 => sample (m+1)

def sizeFor : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | m + 2 => m+9

theorem lengths (n : ℕ) : (labelsFor n).Nodup ∧ (labelsFor n).length = sizeFor n := by
  match n with
  | 0 | 1 => decide
  | m + 2 => exact ⟨sample_nodup _,by simp [labelsFor,sizeFor,sample,base]⟩

theorem sample_closed (n : ℕ) : IsLowerSet (realize P (sample n)) := by
  apply Shape.sample_lower
  rw [P.eight]
  exact sample_contains P _

theorem optimal (n : ℕ) :
    let S := realize P (labelsFor n)
    S.Finite ∧ IsLowerSet S ∧ Tests S n ∧ S.ncard = sizeFor n ∧
      ∀ T : Set (Classes H), T.Finite → Tests T n → sizeFor n ≤ T.ncard := by
  obtain ⟨hf,hs⟩ := realize_size P (lengths n).1
  refine ⟨hf,?_,?_,hs.trans (lengths n).2,?_⟩
  · match n with
    | 0 => intro x y _ hx; simp [labelsFor,realize] at hx
    | 1 => exact chain_closed P
    | m+2 => exact sample_closed P _
  · match n with
    | 0 => exact tests_zero _
    | 1 => exact chain_tests P
    | m+2 =>
      apply (P.tests_iff hf (by omega)).mpr
      exact ⟨sample_contains P _,by rw [hs,(lengths _).2,sizeFor]⟩
  intro T hT ht
  match n with
  | 0 => exact Nat.zero_le _
  | 1 => exact (six_dimensions P).symm.trans_le (ht.one_bound le_rfl hT)
  | m+2 => exact ((P.tests_iff hT (by omega)).mp ht).2

theorem named (m : ℕ) :
    let S := realize P (sample m)
    S.Finite ∧ IsLowerSet S ∧ S.ncard = m + 8 ∧
      ∀ {α : Type*} [Finite α] (t : α → BinaryForms.subdiagram S),
      Set.range (Subtype.val ∘ t) = P.labels '' (singularSet : Set Vertex) →
      ∀ n, (∀ p : language.Formula α, depth p ≤ n →
        (p.Realize (Subtype.val ∘ t) ↔ p.Realize t)) ↔ n ≤ m := by
  obtain ⟨hf,hs⟩ := sample_size P m
  refine ⟨hf,sample_closed P m,hs,?_⟩
  intro α _ t ht n
  rw [P.named_test t hf ht,hs,Nat.add_le_add_iff_right]

theorem integral_sample (ls : List Label) (a : Classes relH)
    (ha : a ∈ realize relationsPanel ls) :
    ∃ l ∈ ls, (relations l.model).Represents a ∧
      (outputs l.model).Represents (polarPair.dual a) := by
  obtain ⟨l,hl,rfl⟩ := ha
  exact ⟨l,hl,l.models⟩

end FiniteHilbert.TernaryCubic.Input
