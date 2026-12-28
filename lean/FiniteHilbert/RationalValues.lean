import FiniteHilbert.DefinedOver
import Mathlib.Algebra.MvPolynomial.Cardinal

/-!
# Regular values of tuples of fractions

The nonvanishing test is part of the specification, so division by
zero never supplies a value of a piecewise rational map.
-/

noncomputable section
open MvPolynomial HilbertModality
namespace FiniteHilbert.Parameters

abbrev Ratios (k : Subfield ℂ) (ι κ : Type) :=
  κ → MvPolynomial ι k × MvPolynomial ι k

namespace Ratios

variable {ι κ : Type} {k L : Subfield ℂ} {x : ι → ℂ} {y : κ → ℂ}

def Regular (f : Ratios k ι κ) (x : ι → ℂ) :=
  ∀ j, aeval x (f j).2 ≠ 0

def value (f : Ratios k ι κ) (x : ι → ℂ) (j : κ) :=
  aeval x (f j).1 / aeval x (f j).2

def Matches (f : Ratios k ι κ) (x : ι → ℂ) (y : κ → ℂ) :=
  Regular f x ∧ value f x = y

theorem matches_iff (f : Ratios k ι κ) (x : ι → ℂ) (y : κ → ℂ) :
    Matches f x y ↔ ∀ j, aeval x (f j).2 ≠ 0 ∧
      aeval x (f j).1 = y j * aeval x (f j).2 := by
  constructor
  · rintro ⟨h,rfl⟩ j
    exact ⟨h j,(div_eq_iff (h j)).mp rfl⟩
  exact fun h ↦ ⟨fun j ↦ (h j).1,funext fun j ↦ (div_eq_iff (h j).1).mpr (h j).2⟩

theorem exists_regular {z : ℂ} (h : z ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ p q : MvPolynomial ι k, aeval x q ≠ 0 ∧ aeval x p / aeval x q = z := by
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_range_iff k x z).mp h
  by_cases hq : aeval x q = 0
  · exact ⟨0,1,by simp,by simp [hq]⟩
  exact ⟨p,q,hq,rfl⟩

theorem exists_matches (h : ∀ j, y j ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ f : Ratios k ι κ, Matches f x y := by
  choose p q hn he using fun j ↦ exists_regular (h j)
  exact ⟨fun j ↦ (p j,q j),hn,funext he⟩

def extend (h : k ≤ L) (f : Ratios k ι κ) : Ratios L ι κ :=
  fun j ↦ (map (Subfield.inclusion h) (f j).1,map (Subfield.inclusion h) (f j).2)

theorem eval_extend (h : k ≤ L) (x : ι → ℂ) (p : MvPolynomial ι k) :
    aeval x (map (Subfield.inclusion h) p) = aeval x p := by
  rw [← eval_over,← eval_over,map_map]
  rfl

theorem matches_extend (h : k ≤ L) (f : Ratios k ι κ) :
    Matches (extend h f) x y ↔ Matches f x y := by
  simp only [matches_iff,extend,eval_extend]

theorem countable (k : Subfield ℂ) [Countable k] [Fintype ι] [Fintype κ] :
    Countable (Ratios k ι κ) := by
  letI : Countable (MvPolynomial ι k) := Cardinal.mk_le_aleph0_iff.mp
    (cardinalMk_le_max.trans (max_le (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance)) le_rfl))
  unfold Ratios
  infer_instance

end FiniteHilbert.Parameters.Ratios
