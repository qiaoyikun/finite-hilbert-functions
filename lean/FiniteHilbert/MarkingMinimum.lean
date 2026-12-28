import FiniteHilbert.OptimalMark
import FiniteHilbert.SmallMarkings

/-! Intrinsic least degree for a single marking over a field containing the moduli field. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {m n t : ℕ} {L : Subfield ℂ} {hd : 2 ≤ d}

def markingDegree (L : Subfield ℂ) (u : Vec d) := sInf (markDegrees L u (fun _ ↦ True))

def HasMark (L : Subfield ℂ) (u : Vec d) : Prop :=
  ∃ i, Set.range (Marked.vector u i) ⊆ (L : Set ℂ)

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
include hL

theorem markingDegree_eq (ht : Separates u t) :
    ∃ i, markingDegree L u = (minpoly L (sample u t i)).natDegree := by
  obtain ⟨i,_,h⟩ := optimal_mark ht hL (P := fun _ ↦ True) ⟨⟨0,by omega⟩,trivial⟩
  exact ⟨i,h.csInf_eq⟩

theorem markingDegree_pos : 0 < markingDegree L u := by
  obtain ⟨t,ht,_⟩ := first_table hd u
  obtain ⟨i,hi⟩ := markingDegree_eq hL ht.1
  rw [hi]
  exact minpoly.natDegree_pos (sample_integral hL t i)

theorem markingDegree_le (ht : Separates u t) (i : Fin d) :
    markingDegree L u ≤ (minpoly L (sample u t i)).natDegree := by
  obtain ⟨hf,he,hv,_⟩ := marked_realization ht hL i
  exact Nat.sInf_le (s := markDegrees L u (fun _ ↦ True)) ⟨_,hf,he,i,trivial,hv⟩

theorem markingDegree_one : markingDegree L u = 1 ↔ HasMark L u := by
  obtain ⟨t,ht,_⟩ := first_table hd u
  constructor
  · intro he
    obtain ⟨i,hi⟩ := markingDegree_eq hL ht.1
    obtain ⟨a,ha⟩ := minpoly.natDegree_eq_one_iff.mp (hi.symm.trans he)
    refine ⟨i,(sample_mem_iff ht.1 (L := L) (fun x hx ↦ hL (ht.over hd k hx)) i).mp ?_⟩
    rw [← ha]
    exact a.property
  rintro ⟨i,hi⟩
  have he : (minpoly L (sample u t i)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨⟨_,sample_mem hi t⟩,rfl⟩
  exact le_antisymm ((markingDegree_le hL ht.1 i).trans he.le) (markingDegree_pos hL)

theorem four_mark (hs : distinct u ≤ 4) : markingDegree L u = 1 := by
  obtain ⟨i,hi⟩ := Marked.singleton_of_four (by omega) hs
  have he := (Marked.descends hd k (P := (· = mult u i)) (i := i) rfl hi).1
  apply (markingDegree_one hL).mpr
  rw [he] at hL
  exact ⟨i,fun _ hx ↦ hL (IntermediateField.subset_adjoin _ _ hx)⟩

end FiniteHilbert.BinaryForms
