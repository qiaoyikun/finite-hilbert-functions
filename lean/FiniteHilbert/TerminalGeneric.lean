import FiniteHilbert.TerminalPeak

/-!
# Exact parameter counts on the dense open set of largest terminal orbits
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (h : Shape H r)
include h

open Parameters

theorem Shape.generic_gap :
    r * lastSize H - maxFiber H = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [h.peak]
  have hn := h.letters_pos
  have he : 0 < embDim H ^ 2 := by positivity
  omega

theorem Shape.uniform_upper (hn : 2 ≤ embDim H) :
    ModalityAtMost H (r * lastSize H - (embDim H + 1)) := by
  have hu := sparse_upper h.irreducible_classes h.total_dimension (small_finite H)
  have hl : embDim H + 1 ≤ embDim H ^ 2 - 1 := by
    have := Nat.mul_le_mul_left (embDim H) hn
    rw [sq]
    omega
  rwa [h.peak,min_assoc,min_eq_right hl,
    show r * lastSize H - min (r * lastSize H) (embDim H + 1) =
      r * lastSize H - (embDim H + 1) by omega] at hu

theorem Shape.generic_counts (k : Subfield ℂ) (m : ℕ) :
    (∃ a ∈ topLevel H, count k a = m) ↔
      m ≤ r * lastSize H + 1 - embDim H ^ 2 ∧ Available k m := by
  rw [top_parameters h.irreducible_classes h.total_dimension,← h.generic_gap]
  apply and_congr_left'
  have := maxFiber_bound h.has_classes h.total_dimension
  omega

theorem Shape.generic_positive (k : Subfield ℂ) {m : ℕ} (hm : 0 < m) :
    Nonempty ({a : Classes H // a ∈ topLevel H ∧ count k a = m} ≃ ℂ) ↔
      m ≤ r * lastSize H + 1 - embDim H ^ 2 ∧ Available k m := by
  rw [top_positive h.irreducible_classes h.total_dimension k hm,← h.generic_gap]
  apply and_congr_left'
  have := maxFiber_bound h.has_classes h.total_dimension
  omega

theorem Shape.generic_algebraic (k : Subfield ℂ) (hp : embDim H ^ 2 ≤ r * lastSize H) :
    Nonempty ({a : Classes H // a ∈ topLevel H ∧ count k a = 0} ≃ k) :=
  top_algebraic h.irreducible_classes h.total_dimension k (by have := h.generic_gap; omega)

theorem Shape.upper_on_open (k : Subfield ℂ) {a : Classes H} (ha : a ∈ topLevel H) :
    count k a ≤ r * lastSize H + 1 - embDim H ^ 2 :=
  ((h.generic_counts k _).mp ⟨a,ha,rfl⟩).1

theorem Shape.excess (k : Subfield ℂ) {a : Classes H}
    (ha : r * lastSize H + 1 - embDim H ^ 2 < count k a) :
    fiberDimension a < maxFiber H := by
  exact lt_of_le_of_ne (le_maxFiber a) fun h' ↦ ha.not_ge (h.upper_on_open k h')

theorem Shape.peak_labels (a : Classes H) (ha : a ∈ topLevel H) :
    derivations a = embDim H * (radicalDim H - embDim H) +
      max 1 (embDim H ^ 2 - r * lastSize H) ∧
    orbitDimension a = (radicalDim H - embDim H) * radicalDim H +
      min (r * lastSize H) (embDim H ^ 2 - 1) := by
  have hp := (h.top_iff a).mp ha
  refine ⟨?_,by rw [orbit_shift,hp,offset,add_comm]⟩
  have hd : fiberDimension a + derivations a = embDim H * radicalDim H :=
    (class_dimensions a _ (lawOrbit_refl _)).2
  have he := Nat.mul_le_mul_left (embDim H) (emb_le_rad H)
  have hn := h.letters_pos
  have : 0 < embDim H ^ 2 := by positivity
  rw [Nat.mul_sub,← sq]
  rw [← sq] at he
  omega

end FiniteHilbert.Terminal
