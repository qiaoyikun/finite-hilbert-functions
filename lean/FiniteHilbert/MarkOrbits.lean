import FiniteHilbert.MarkDegree
import FiniteHilbert.CommonFibres
import FiniteHilbert.AlgebraicConjugates
import FiniteHilbert.PointOrbits

/-!
# Irreducible factors and orbits of marks

The degree is exactly the size of the whole orbit. Multiplicity
is constant on that orbit.
-/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
open HilbertModality hiding X
namespace FiniteHilbert.Moments
open Parameters Descent
variable {d t m : ℕ} {u : Vec d} {i j : Fin d} {z : ℂ} {k L : Subfield ℂ}

variable {hd : 2 ≤ d} {P : ℕ → Prop}

variable (ht : Separates u t) (hL : moduliField k ((relationDiagram hd).map u) ≤ L)

theorem marked_factor_image (t : ℕ) (P : ℕ → Prop) :
    Parameters.factors (markedOver hL t P) =
      (fun i ↦ minpoly L (sample u t i)) '' {i | P (mult u i)} := by
  rw [factors_eq _ (markedOver_monic hL t P).ne_zero]
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (markedOver_zero hL).mp hz
    exact ⟨i,hi,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,(markedOver_zero hL).mpr ⟨i,hi,rfl⟩,rfl⟩

include ht hL

theorem marked_factor_iff (i j : Fin d) :
    minpoly L (sample u t i) = minpoly L (sample u t j) ↔
      Marked.vector u j ∈ conjugates L (Marked.vector u i) := by
  rw [minpoly_eq_iff_conjugate (sample_integral hL t i).isAlgebraic]
  exact ⟨fun ⟨σ,hs,he⟩ ↦ ⟨σ,hs,(sample_action ht hL hs).mp he⟩,
    fun ⟨σ,hs,he⟩ ↦ ⟨σ,hs,(sample_action ht hL hs).mpr he⟩⟩

theorem marked_factor_orbits (P : ℕ → Prop) :
    ∃ e : Parameters.factors (markedOver hL t P) ≃
        ((fun i ↦ conjugates L (Marked.vector u i)) '' {i | P (mult u i)}),
      ∀ q, q.val.natDegree = (e q).val.ncard ∧
        ∀ i, minpoly L (sample u t i) = q.val ↔ Marked.vector u i ∈ (e q).val := by
  obtain ⟨e,h⟩ := common_fibres (g := fun i ↦ conjugates L (Marked.vector u i))
    (marked_factor_image hL t P)
    (fun i _ j _ ↦ (marked_factor_iff ht hL i j).trans conjugates_eq_iff.symm)
  refine ⟨e,fun q ↦ ?_⟩
  obtain ⟨i,_,hf,ho⟩ := h q
  rw [← hf,← ho]
  exact ⟨marked_degree ht hL i,fun j ↦ eq_comm.trans (marked_factor_iff ht hL i j)⟩


theorem marked_factor_count (P : ℕ → Prop) :
    (Parameters.factors (markedOver hL t P)).ncard =
      ((fun i ↦ conjugates L (Marked.vector u i)) '' {i | P (mult u i)}).ncard := by
  obtain ⟨e,_⟩ := marked_factor_orbits ht hL P
  exact Nat.card_congr e

theorem marked_irreducible (P : ℕ → Prop) :
    Irreducible (markedOver hL t P) ↔
      ∃ i, P (mult u i) ∧ ∀ j, P (mult u j) →
        Marked.vector u j ∈ conjugates L (Marked.vector u i) := by
  rw [irreducible_iff_one_factor (markedOver_monic hL t P) (markedOver_separable hL t P),
    marked_factor_count ht,Set.ncard_eq_one]
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨i,hi,rfl⟩ := hB.ge (Set.mem_singleton B)
    refine ⟨i,hi,fun j hj ↦ conjugates_eq_iff.mp ?_⟩
    exact Eq.symm (Set.mem_singleton_iff.mp (hB.le ⟨j,hj,rfl⟩))
  rintro ⟨i,hi,hh⟩
  refine ⟨conjugates L (Marked.vector u i),Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact (conjugates_eq_iff.mpr (hh j hj)).symm
  exact Set.singleton_subset_iff.mpr ⟨i,hi,rfl⟩

end FiniteHilbert.Moments
