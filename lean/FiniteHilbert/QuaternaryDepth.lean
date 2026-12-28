import FiniteHilbert.QuaternaryForced
import FiniteHilbert.OptimalDepth

/-! From depth two on, every test consists of all fixed classes and at least n-1 simple pencils. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.Segre.Four

open CofiniteDiagram
open BinaryForms (subdiagram)

variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

include P in
theorem Panel.lower_bound (ht : Tests S n) (hn : 2 ≤ n) (hf : S.Finite) :
    n + 20 ≤ S.ncard := by
  have hs := P.lower_required ht hn
  obtain ⟨g,hg,hm,hl⟩ := P.terminal.level_sample P.one ht
  have hb : n ≤ (S \ (topLevel H)ᶜ).ncard :=
    count_le hg hf.diff (fun i ↦ ⟨hm i,not_not.mpr (hl i)⟩)
  rw [← Set.ncard_diff_add_ncard_of_subset hs hf,P.twenty]
  exact Nat.add_le_add_right hb _

include P in
theorem Panel.minimum_eq (hn : 1 ≤ n) : Shape.minimum H n = n + 20 := by
  rw [Shape.minimum,Shape.demand,P.irregular,P.count,P.single,Set.ncard_singleton,
    if_neg one_ne_zero]
  omega

theorem Panel.tests_iff (hf : S.Finite) (hn : 2 ≤ n) :
    Tests S n ↔ P.fixedSet ⊆ S ∧ n + 20 ≤ S.ncard := by
  refine ⟨fun ht ↦ ⟨P.fixed_required ht hn,P.lower_bound ht hn hf⟩,?_⟩
  rw [← P.irregular,← P.minimum_eq (by omega : 1 ≤ n)]
  exact fun ⟨hs,hc⟩ ↦ Shape.sufficient hs hf hc

include P in
theorem Panel.closed (ht : Tests S n) (hn : 2 ≤ n) : IsLowerSet S :=
  Shape.sample_lower (by rw [P.irregular]; exact P.fixed_required ht hn)

end FiniteHilbert.Segre.Four
