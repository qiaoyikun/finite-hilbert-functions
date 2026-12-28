import FiniteHilbert.InfiniteSlopeFields
import FiniteHilbert.SlopeSquares

/-! Stable triples for both exceptional fibres and all quadratic generators. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

def oppositeTriple (z : ℂ) : Set ℂ := insert 0 (pair z)

theorem opposite_card (hz : z ≠ 0) : (oppositeTriple z).ncard = 3 := by
  have hh : 0 ∉ pair z := by simp [pair_eq,hz.symm,hz]
  rw [oppositeTriple,Set.ncard_insert_of_notMem hh (pair_finite _),pair_card hz]

theorem opposite_stable (h : z^2 ∈ k) : StableScalars k (oppositeTriple z) := by
  rintro x (rfl|hx) σ hσ
  · exact .inl (map_zero σ)
  right
  change x^2 = z^2 at hx
  change σ x ^ 2 = z^2
  rw [← map_pow,hx,hσ.1 _ h]

theorem opposite_field (k : Subfield ℂ) (z : ℂ) :
    adjoin k (oppositeTriple z) = adjoin k {z} := by
  refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr
    (subset_adjoin _ _ (.inr (show z ∈ pair z from rfl))))
  exact Set.insert_subset (zero_mem _) (pair_subset (k := (adjoin k {z}).toSubfield)
    (mem_adjoin_simple_self k z))

theorem opposite_classes (hz : z ≠ 0) (h : z^2 ∈ k) :
    (classesFor (adjoin k {z})).Infinite := by
  rw [← opposite_field]
  exact infinite_classes (opposite_stable h) (opposite_card hz)

theorem square_mem_of_one (h : t.val.getD 0 ∈ k) (hs : (squared t).ncard = 1)
    (hx : x ∈ fiber t) : (x-1)^2 ∈ k := by
  have hm : (x-1)^2 ∈ squared t := ⟨x,hx,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  obtain ⟨a,ha⟩ := Set.ncard_eq_one.mp hs
  exact (Set.mem_singleton_iff.mp (ha.le (squared_stable h hm hσ))).trans
    (Set.mem_singleton_iff.mp (ha.le hm)).symm

end FiniteHilbert.Segre.Four.Chart
