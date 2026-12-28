import FiniteHilbert.OrdinaryCount
import FiniteHilbert.ShortSample

/-! Eventual minimum size and a characterization of every exact finite test. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Diagrams
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} {S : Set (Classes H)} {m n : ℕ}
variable (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)

theorem enough_ordinary (hs : (regular H)ᶜ ⊆ S)
    (f : Fin (demand H n) → Classes H) (hi : Function.Injective f)
    (hm : ∀ i, f i ∈ S ∩ regular H) : Tests S n := by
  revert f
  rw [demand]
  by_cases he : (exceptionalTop H).ncard = 0
  · rw [if_pos he]
    exact fun _ hi hm p hp ↦ sample_sentence hs hi hm p hp
  · rw [if_neg he]
    intro f hi hm
    obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero he
    cases n with
    | zero => exact tests_zero _
    | succ n => exact short_sample hs hy.1 hy.2 hi hm

theorem sufficient (hs : (regular H)ᶜ ⊆ S) (hf : S.Finite)
    (hn : minimum H n ≤ S.ncard) : Tests S n := by
  rw [← regular_count hs hf,minimum,Nat.add_le_add_iff_left] at hn
  obtain ⟨f,hi,hm⟩ := pick (hf.inter_of_left _) hn
  exact enough_ordinary hs f hi hm

include h hp

theorem depth_iff (hf : S.Finite) (hs : smallLevels H n)
    (hn : (exceptionalTop H).ncard + 2 ≤ n) :
    Tests S n ↔ (regular H)ᶜ ⊆ S ∧ minimum H n ≤ S.ncard := by
  refine ⟨fun ht ↦ ?_,fun ⟨he,hl⟩ ↦ sufficient he hf hl⟩
  have he := h.fill_irregular hp ht hs hn
  rw [← regular_count he hf,minimum,Nat.add_le_add_iff_left]
  exact ⟨he,h.count_ordinary hp ht he hf hn⟩

theorem bounded_models (k : Subfield ℂ) (n : ℕ) :
    ∃ S : Set (Classes H), S.Finite ∧ IsLowerSet S ∧ (regular H)ᶜ ⊆ S ∧
      S.ncard = minimum H n ∧ (∀ a ∈ S ∩ regular H, Descent.HasForm k a) ∧ Tests S n := by
  obtain ⟨S,hf,hl,hs,hc,hk,_⟩ := h.finite_sample hp k (demand H n)
  exact ⟨S,hf,hl,hs,hc,hk,sufficient hs hf hc.ge⟩

theorem minimum_depth (hs : smallLevels H n) (hn : (exceptionalTop H).ncard + 2 ≤ n) :
    IsLeast {k : ℕ | ∃ S : Set (Classes H), S.Finite ∧ Tests S n ∧ S.ncard = k}
      (minimum H n) := by
  obtain ⟨S,hf,_,_,hc,_,ht⟩ := h.bounded_models hp ⊥ n
  refine ⟨⟨S,hf,ht,hc⟩,?_⟩
  rintro _ ⟨T,hf,ht,rfl⟩
  exact ((h.depth_iff hp hf hs hn).mp ht).2

end FiniteHilbert.Terminal.Shape
