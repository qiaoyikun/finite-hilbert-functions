import FiniteHilbert.OddDescent
import FiniteHilbert.MarkDegree
import FiniteHilbert.PointOrbits

/-! One odd field orbit suffices if its marking distinguishes a point. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Brackets
open BinaryForms Parameters Descent
open scoped Classical

variable {d : ℕ} {u : Vec d} {k L : Subfield ℂ} {hd : 2 ≤ d}
  {σ : ℂ ≃+* ℂ} {B : Finset (Vec (d+1))} {P : ℕ → Prop}

open Moments
variable {i j : Fin d} {t : ℕ}

def Identifies (u : Vec d) (i : Fin d) : Prop :=
  ∀ j, Marked.vector u i = Marked.vector u j → u i = u j

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)

include hL

theorem Identifies.conjugate (hi : Identifies u i)
    (hj : Marked.vector u j ∈ conjugates L (Marked.vector u i)) : Identifies u j := by
  obtain ⟨σ,hs,he⟩ := hj
  obtain ⟨π,hp,hv⟩ := projective_permutation hL hs
  have hm : σ ∘ u ∈ images (u ∘ π) := hp.lift (RingHom.id ℂ)
  have h (l : Fin d) (hl : Marked.vector u j = Marked.vector u l) : u (π i) = u l := by
    obtain ⟨l,rfl⟩ := π.surjective l
    have hvl : Marked.vector u i = Marked.vector u l := by
      funext a
      exact σ.injective (congrFun (he.trans (hl.trans (hv l).symm)) a)
    exact (images.blocks hm i l).mpr (congrArg σ (hi l hvl))
  exact fun l hl ↦ (h j rfl).symm.trans (h l hl)

theorem Identifies.stable (hi : Identifies u i) :
    StableMarks L u (marked_finite hL i).toFinset := by
  constructor
  · intro z hz
    obtain ⟨j,_,he⟩ := Marked.mem_vectors.mp
      (marked_subset hL i ((marked_finite hL i).mem_toFinset.mp hz))
    exact ⟨j,he⟩
  · intro σ hs z hz
    obtain ⟨τ,hτ,rfl⟩ := (marked_finite hL i).mem_toFinset.mp hz
    exact (marked_finite hL i).mem_toFinset.mpr ⟨_,hτ.trans hs,rfl⟩
  intro j l hj
  exact hi.conjugate hL ((marked_finite hL i).mem_toFinset.mp hj) l

theorem odd_orbit (hi : Identifies u i) (ho : Odd (conjugates L (Marked.vector u i)).ncard) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) :=
  (hi.stable hL).descent hL (by rwa [← Set.ncard_eq_toFinset_card _ (marked_finite hL i)])

theorem odd_factor (ht : Separates u t) (hi : Identifies u i)
    (ho : Odd (minpoly L (sample u t i)).natDegree) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  rw [marked_degree ht hL] at ho
  exact odd_orbit hL hi ho

end FiniteHilbert.Brackets
