import FiniteHilbert.CommonRealization
import FiniteHilbert.ProfileReindex
import FiniteHilbert.ProfileOrder

/-! Simultaneous incoming arrows. The condition of having at
least three points matters only when the set of labels is empty. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}
open Presentation Parameters Descent
variable {H : HF} (D : Diagram H d) {x y : Classes H}
variable {k : Subfield ℂ} {S : Set (Classes H)}

def sources (J : Finset ℕ) : Set (Classes H) :=
  {x | ∃ u : Vec d, D.map u = x ∧ 3 ≤ distinct u ∧ J ⊆ sizes u}

theorem map_mem : D.map u ∈ sources D J ↔ 3 ≤ distinct u ∧ J ⊆ sizes u := by
  constructor
  · rintro ⟨v,hv,hs,hj⟩
    have hp := D.profile hv
    rw [← hp.1,← hp.sizes_eq]
    exact ⟨hs,hj⟩
  exact fun h ↦ ⟨u,rfl,h⟩

theorem arrow_iff {j : ℕ} (hj : Valid d j) :
    Arrow (D.map u) (D.twoPoint j) ↔ 3 ≤ distinct u ∧ j ∈ sizes u := by
  rw [D.arrow_two hj,size_iff hj.2]

theorem arrows_iff (hv : Labels d J) (hn : J.Nonempty) :
    x ∈ sources D J ↔ ∀ j ∈ J, Arrow x (D.twoPoint j) := by
  obtain ⟨u,rfl⟩ := D.onto x
  rw [map_mem]
  constructor
  · exact fun h j hj ↦ (arrow_iff D (hv j hj)).mpr ⟨h.1,h.2 hj⟩
  intro h
  obtain ⟨j,hj⟩ := hn
  exact ⟨((arrow_iff D (hv j hj)).mp (h j hj)).1,
    fun i hi ↦ ((arrow_iff D (hv i hi)).mp (h i hi)).2⟩

theorem nonempty (hv : Labels d J) :
    (sources D J).Nonempty ↔ demand J ≤ d ∧ 3 ≤ capacity d J := by
  constructor
  · rintro ⟨_,u,rfl,hs,hj⟩
    exact ⟨(support_le hj).1,hs.trans (support_le hj).2⟩
  rintro ⟨hw,hs⟩
  obtain ⟨u,hj,he⟩ := realize hv hw
  exact ⟨_,u,rfl,hs.trans_eq he.symm,hj⟩

theorem singleton (hv : Labels d J) (hw : demand J ≤ d) (hs : capacity d J = 3) :
    ∃ u : Vec d, distinct u = 3 ∧ sources D J = {D.map u} := by
  obtain ⟨u,hj,he⟩ := realize hv hw
  refine ⟨u,he.trans hs,Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ((map_mem D).mpr ⟨by omega,hj⟩))⟩
  rintro _ ⟨v,rfl,hv,hv'⟩
  have hl := (support_le hv').2
  exact D.few (full_profile hv' hj (by omega) he) (by omega)

theorem max_support (hv : Labels d J) (hw : demand J ≤ d) (hs : 3 ≤ capacity d J) :
    ∃ u : Vec d, distinct u = capacity d J ∧ D.map u ∈ sources D J := by
  obtain ⟨u,hj,he⟩ := realize hv hw
  exact ⟨u,he,(map_mem D).mpr ⟨by omega,hj⟩⟩

end FiniteHilbert.BinaryForms.Common
