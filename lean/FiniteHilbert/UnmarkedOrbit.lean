import FiniteHilbert.OrderDescent
import FiniteHilbert.MarkingMinimum

/-! An odd orbit of a single marked class suffices. The class need
not distinguish one underlying point. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}
open Descent Moments
variable {P : ℕ → Prop} {t m : ℕ}

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
include hL

theorem orbit_family (i : Fin d) : Family L u (marked_finite hL i).toFinset := by
  constructor
  · intro z hz
    obtain ⟨j,_,he⟩ := Marked.mem_vectors.mp
      (marked_subset hL i ((marked_finite hL i).mem_toFinset.mp hz))
    exact ⟨j,he⟩
  intro σ hs z hz
  obtain ⟨τ,hτ,rfl⟩ := (marked_finite hL i).mem_toFinset.mp hz
  exact (marked_finite hL i).mem_toFinset.mpr ⟨_,hτ.trans hs,rfl⟩

theorem odd_orbit (ho : Odd (conjugates L (Marked.vector u i)).ncard) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) :=
  (orbit_family hL i).odd hL (by rwa [← Set.ncard_eq_toFinset_card _ (marked_finite hL i)])

theorem odd_factor (ht : Separates u t) (ho : Odd (minpoly L (sample u t i)).natDegree) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  rw [marked_degree ht hL] at ho
  exact odd_orbit hL ho

theorem odd_minimum (ho : Odd (markingDegree L u)) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  obtain ⟨t,ht,_⟩ := first_table hd u
  obtain ⟨i,hi⟩ := markingDegree_eq hL ht.1
  exact odd_factor hL ht.1 (hi ▸ ho : Odd (minpoly L (sample u t i)).natDegree)

end FiniteHilbert.BinaryForms.Ordered
