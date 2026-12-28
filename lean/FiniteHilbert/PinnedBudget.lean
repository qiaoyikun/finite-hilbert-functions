import FiniteHilbert.LayerLoss
import FiniteHilbert.SpectrumLift

/-!
# Recording the operator with the entire spectrum specified

The geometric multiplicity at the center is the only possible excess.
In a pair step the squared difference pays for the loss of unmatched
eigenvectors. In a self step the next sign is opposite.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

variable {ι : Type} [Fintype ι] (C : Transport V ι) (Z : Set ℂ) (S : Finset ℂ) (c : ℂ)

def PinnedBudget (h : Stable A U) (s : Bool) : Prop :=
  ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
    Y.ncard + 2*size (part h) s + loss S (spectrumAt (part h) c) c ≤
      Z.ncard + (finrank ℂ U)^2 + (if s then 0 else nullity (part h))

omit [Fintype ι] in
theorem pinned_zero (h : Stable A U) (hn : finrank ℂ U = 0) (s : Bool) (hf : Z.Finite) :
    PinnedBudget C Z S c h s := by
  obtain ⟨X,_,_,hb⟩ := charged_zero C h hn s
  have hl : loss S (spectrumAt (part h) c) c = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have he := shifted_rank h ((x-c)/2)
    unfold spectrumAt
    omega
  have hz : nullity (part h) = 0 := by have := restricted_rank h; omega
  have he : X.ncard = 0 ∧ size (part h) s = 0 := by
    unfold Budget at hb
    rw [hn] at hb
    omega
  refine ⟨Z,hf,Set.Subset.rfl,?_,by simp [he.2,hl,hn,hz]⟩
  intro σ hσ _ x hx
  rw [Submodule.finrank_eq_zero.mp hn,Submodule.mem_bot] at hx
  have he' : C.act σ (0 : V) = 0 := by simpa using C.sub σ (0 : V) 0
  rw [hx,map_zero,he',map_zero]

theorem pinned_self (h : Stable A U) (s : Bool) (ih : PinnedBudget C Z S c h.image (!s)) :
    PinnedBudget C Z S c h s := by
  obtain ⟨X,hx,hz,hr,hb⟩ := ih
  obtain ⟨Y,hy,hxy,hr',hk⟩ := lift_pinned_zero C h hx hr
  refine ⟨Y,hy,hz.trans hxy,hr',?_⟩
  rw [self_loss S c h]
  have ht := h.self.self_bound s
  have hu := triangle_count (nullity (part h))
  have := nullity_decreases h
  cases s <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true]
    at hb ht ⊢ <;> omega

theorem pinned_pair (h : Stable A U) (s : Bool) (ha : a ≠ 0) (hp : pinned Z a)
    (ih : PinnedBudget C Z S c ((h.shifted a).shifted (-a)) s) :
    PinnedBudget C Z S c h s := by
  obtain ⟨X,hx,hz,hr,hb⟩ := ih
  obtain ⟨Y,hy,hxy,hr',hk⟩ := lift_pinned_pair C h ha hx (pinned_mono hp hz) hr
  refine ⟨Y,hy,hz.trans hxy,hr',?_⟩
  have ht := (h.double a).pair_bound ha s
  have hl := pair_loss S c h a
  have hu : nullity (part ((h.shifted a).shifted (-a))) ≤ nullity (part h) := by
    rw [restricted_nullity,restricted_nullity]
    exact Submodule.finrank_mono
      (inf_le_inf_right _ (((h.shifted a).shift (-a)).trans (h.shift a)))
  split_ifs at * <;> omega

theorem pinned_budget (h : Stable A U) (s : Bool) (hf : Z.Finite)
    (hz : ∀ a, Root A a → pinned Z a) :
    PinnedBudget C Z S c h s := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U s with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · exact pinned_zero C Z S c h hn s hf
    rcases Nat.eq_zero_or_pos (nullity (part h)) with he|he
    · obtain ⟨a,ha,hh⟩ := nonzero_shift h (by omega) he
      apply pinned_pair C Z S c h s ha (hz a (root_ambient h hh))
      have := shifted_rank h a
      have := paired_rank h ha
      exact ih (finrank ℂ ((U.map (factor A a)).map (factor A (-a)))) (by omega) _ _ rfl
    apply pinned_self C Z S c h
    have := restricted_rank h
    exact ih (finrank ℂ (U.map A)) (by omega) _ _ rfl

end FiniteHilbert.Terminal.Quadrics
