import FiniteHilbert.TopParameters
import FiniteHilbert.TerminalThresholds

/-!
# The greatest class and the open stratum of a terminal locus
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)

open Parameters
include h

theorem maximum_eq (hp : r * lastSize H ≤ embDim H ^ 2) :
    maxFiber H = min (r * lastSize H) (embDim H ^ 2 - 1) := by
  have hu := (h.small_exact hp).2
  have hh := defect_bound h.has_classes h.total_dimension
  have hl : r * lastSize H - maxFiber H ≤ r * lastSize H + 1 - embDim H ^ 2 :=
    le_of_not_gt fun he ↦ hu (modalityAtLeast_mono he hh)
  have := h.maximum_le
  omega

theorem greatest (a : Classes H) : IsTop a ↔ fiberDimension a = r * lastSize H :=
  greatest_iff h.irreducible_classes h.total_dimension a

theorem greatest_iff_finite : (∃ a : Classes H, IsTop a) ↔ Finite (Classes H) := by
  rw [greatest_exists_iff h.irreducible_classes h.total_dimension,h.finite_iff]
  have hn := h.letters_pos
  have ht : 0 < embDim H ^ 2 := by positivity
  constructor
  · intro he
    have := h.maximum_le
    omega
  intro he
  rw [h.maximum_eq he.le]
  omega

theorem continuum_maximal (hp : embDim H ^ 2 ≤ r * lastSize H) :
    Nonempty (↥(topLevel H) ≃ ℂ) ∧ Nonempty ({a : Classes H // IsMax a} ≃ ℂ) := by
  apply largest_continuum h.irreducible_classes h.total_dimension
  have hn := h.letters_pos
  have ht : 0 < embDim H ^ 2 := by positivity
  have := h.maximum_le
  omega

theorem maximal_counts (k : Subfield ℂ) {m : ℕ} (hm : 0 < m)
    (hp : embDim H ^ 2 + m ≤ r * lastSize H + 1) (ha : Available k m) :
    Nonempty ({a : Classes H // IsMax a ∧ count k a = m} ≃ ℂ) := by
  apply maximal_positive h.irreducible_classes h.total_dimension k hm _ ha
  have hn := h.letters_pos
  have ht : 0 < embDim H ^ 2 := by positivity
  have := h.maximum_le
  omega

theorem sharp_aut (a : Classes H) :
    derivations a = embDim H * (radicalDim H - embDim H) + 1 ↔
      fiberDimension a = embDim H ^ 2 - 1 := by
  have ha : fiberDimension a + derivations a = embDim H * radicalDim H :=
    (class_dimensions a _ (lawOrbit_refl _)).2
  have hn := h.letters_pos
  have ht : 0 < embDim H ^ 2 := by positivity
  have hm := Nat.mul_le_mul_left (embDim H) (emb_le_rad H)
  rw [Nat.mul_sub,← sq]
  rw [← sq] at hm
  omega

theorem equality_level (hp : r * lastSize H = embDim H ^ 2) :
    topLevel H = {a : Classes H |
      derivations a = embDim H * (radicalDim H - embDim H) + 1} := by
  ext a
  rw [Set.mem_setOf_eq,h.sharp_aut,topLevel,levelSet,Set.mem_setOf_eq,h.maximum_eq hp.le,
    hp,min_eq_right (Nat.sub_le _ _)]

end FiniteHilbert.Terminal.Shape
