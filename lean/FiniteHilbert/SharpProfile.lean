import FiniteHilbert.SharpLayers

/-!
# The numerical test

In each degree keep an initial segment in the number of letters outside
the final block. The threshold is uniquely determined by the Hilbert
coefficient if the layer exists.
-/

open HilbertModality
namespace FiniteHilbert.Monomial.Sharp.Side
open Enumerate

def threshold (s : Side) (H : HF) (j : ℕ) : ℕ :=
  Nat.findGreatest (fun c ↦ s.size (embDim H) j c = coeff H j) j

def Fits (s : Side) (H : HF) : Prop :=
  (∀ j ≤ lastDegree H, s.size (embDim H) j (s.threshold H j) = coeff H j) ∧
  ∀ j < lastDegree H, s.threshold H j < j → s.threshold H (j+1) < s.threshold H j

def test (s : Side) (H : HF) : Bool :=
  (List.range (lastDegree H + 1)).all (fun j ↦
    s.size (embDim H) j (s.threshold H j) == coeff H j) &&
  (List.range (lastDegree H)).all (fun j ↦
    decide (s.threshold H j < j → s.threshold H (j+1) < s.threshold H j))

variable (s : Side) {H : HF} {j c : ℕ}

theorem test_iff : s.test H = true ↔ s.Fits H := by
  simp only [test,Fits,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff,beq_iff_eq,decide_eq_true_eq]

theorem threshold_le (H : HF) (j : ℕ) : s.threshold H j ≤ j := Nat.findGreatest_le _

variable (hn : 2 ≤ embDim H)

include hn in
theorem threshold_eq (hc : c ≤ j) (he : s.size (embDim H) j c = coeff H j) :
    s.threshold H j = c :=
  s.size_inj hn (s.threshold_le H j) hc ((Nat.findGreatest_spec
    (P := fun k ↦ s.size (embDim H) j k = coeff H j) hc he).trans he.symm)

include hn in
theorem fits_iff :
    s.Fits H ↔ ∃ f : ℕ → ℕ,
      (∀ j ≤ lastDegree H, f j ≤ j ∧ s.size (embDim H) j (f j) = coeff H j) ∧
      ∀ j < lastDegree H, f j < j → f (j+1) < f j := by
  constructor
  · intro h
    exact ⟨s.threshold H,fun j hj ↦ ⟨s.threshold_le _ _,h.1 j hj⟩,h.2⟩
  rintro ⟨f,hf,h⟩
  have he (j) (hj : j ≤ lastDegree H) : s.threshold H j = f j :=
    s.threshold_eq hn (hf j hj).1 (hf j hj).2
  refine ⟨fun j hj ↦ by rw [he j hj]; exact (hf j hj).2,?_⟩
  intro j hj
  rw [he j hj.le,he _ hj]
  exact h j hj

noncomputable section

def standard (s : Side) {H : HF} (hn : 2 ≤ embDim H) : Finset (Word (embDim H)) :=
  (Finset.range (lastDegree H + 1)).biUnion fun k ↦ s.band hn k (s.threshold H k)

theorem mem_standard {w : Word (embDim H)} :
    w ∈ s.standard hn ↔ w.card ≤ lastDegree H ∧ s.cost hn w ≤ s.threshold H w.card := by
  simp only [standard,Finset.mem_biUnion,Finset.mem_range, Nat.lt_succ_iff,mem_band]
  constructor
  · rintro ⟨k,hk,hc,h⟩
    rw [hc]
    exact ⟨hk,h⟩
  exact fun h ↦ ⟨_,h.1,rfl,h.2⟩

theorem layer_standard (hj : j ≤ lastDegree H) :
    layer (s.standard hn) j = s.band hn j (s.threshold H j) := by
  ext w
  rw [mem_layer,mem_standard,mem_band]
  constructor
  · rintro ⟨⟨_,hc⟩,hw⟩
    exact ⟨hw,hw ▸ hc⟩
  rintro ⟨hw,hc⟩
  exact ⟨by rw [hw]; exact ⟨hj,hc⟩,hw⟩

theorem standard_shifted : Shifted (s.standard hn) := by
  intro i j hij w hw
  rw [mem_standard,cost_add,Multiset.card_add,Multiset.card_singleton] at hw ⊢
  exact ⟨hw.1,(Nat.add_le_add_right (s.letter_antitone hn hij) _).trans hw.2⟩

theorem standard_diagram (hf : s.Fits H) : Diagram H (s.standard hn) := by
  apply And.left ∘ full_iff.mp
  refine ⟨(s.mem_standard hn).mpr (by simp [cost_zero]),
    fun w h ↦ ((s.mem_standard hn).mp h).1,?_,s.standard_shifted hn,?_⟩
  · intro w hw i hi
    obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hi
    rw [Multiset.erase_cons_head]
    rw [← Multiset.singleton_add,mem_standard,cost_add,Multiset.card_add,Multiset.card_singleton,
      add_comm 1] at hw
    rw [mem_standard]
    refine ⟨by omega,?_⟩
    by_cases h : s.threshold H v.card < v.card
    · have := hf.2 _ hw.1 h
      omega
    exact (s.cost_bound hn v).trans (le_of_not_gt h)
  intro i hi
  rw [s.layer_standard hn hi,s.band_card hn (s.threshold_le H i),hf.1 i hi]

end
end FiniteHilbert.Monomial.Sharp.Side
