import FiniteHilbert.ExactMaximum
import FiniteHilbert.ScalarConstraints

/-!
# Recovering the degree and largest support for an exact scalar neighbourhood

The largest label is the degree. The remaining labels are precisely
the distinct parts of a partition of this degree.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open BinaryForms

variable {n r l : ℕ} {u v : Vec r} {J : Finset ℕ} {js p : List ℕ}

def degree (J : Finset ℕ) := J.sup id

theorem degree_le (hv : Common.Labels n J) : degree J ≤ n :=
  Finset.sup_le (fun i hi ↦ (hv i hi).2)

theorem degree_eq (u : Vec r) : degree (exponents u) = r := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rcases mem_exponents.mp hi with rfl|⟨a,rfl⟩
    · exact le_rfl
    exact mult_le u a
  exact Finset.le_sup (f := id) (s := exponents u) (b := r) (mem_exponents.mpr (.inl rfl))

theorem exponents_of (hw : BinaryForms.Exact.weights u = ↑p) :
    exponents u = (r::p).toFinset := by
  ext i
  rw [mem_exponents,List.mem_toFinset,List.mem_cons,← BinaryForms.Exact.mem_weights,
    hw,Multiset.mem_coe]

theorem transport (hu : SameProfile u v) : exponents u = exponents v := by
  have f {x y : Vec r} (h : SameProfile x y) : exponents x ⊆ exponents y :=
    Common.weights_iff.mp ((Common.weights_iff.mpr (Finset.Subset.refl _)).transport h)
  exact Finset.Subset.antisymm (f hu) (f ⟨hu.1.symm,hu.2.symm⟩)

open BinaryForms.Exact in
def best (js : List ℕ) :=
  let d := degree js.toFinset
  let ps := (partitions d).filter fun p ↦ sameSet (d::p) js
  (ps.map List.length).foldr max 0

open BinaryForms.Exact in
theorem best_iff (hl : 0 < l) :
    l ≤ LongScalar.Exact.best js ↔ ∃ u : Vec (degree js.toFinset), l ≤ distinct u ∧ exponents u = js.toFinset := by
  rw [LongScalar.Exact.best,foldr_max _ hl]
  simp only [List.mem_map,List.mem_filter,sameSet_iff,mem_partitions]
  constructor
  · rintro ⟨_,⟨p,⟨hp,hj⟩,rfl⟩,hm⟩
    obtain ⟨u,hu⟩ := realize hp.positive hp.sum
    exact ⟨u,hm.trans_eq (length_of hu).symm,(exponents_of hu).trans hj⟩
  rintro ⟨u,hm,hj⟩
  obtain ⟨p,hp,hw⟩ := exists_list u
  exact ⟨_,⟨p,⟨hp,(exponents_of hw).symm.trans hj⟩,rfl⟩,hm.trans_eq (length_of hw)⟩

end FiniteHilbert.LongScalar.Exact
