import FiniteHilbert.ScalarExactDimension
import FiniteHilbert.SourceQueryProof

/-!
# Calculator for exact scalar source families
-/

open HilbertModality
namespace FiniteHilbert.SourceQuery

open LongScalar Parameters Descent
variable {n e : ℕ} {js : List ℕ} {R : Result}

def scalarExact (js : List ℕ) : Result :=
  let b := LongScalar.Exact.best js
  if 2 ≤ b then
    if b = 2 then .finite 1 else .infinite (b - 2)
  else .empty

def scalarExact? (n : ℕ) (js : List ℕ) : Option Result :=
  if ∀ j ∈ js, 1 ≤ j ∧ j ≤ n then some (scalarExact js) else none

theorem scalarExact_ok : scalarExact? n js = some R ↔
    LongScalar.Common.Labels n js.toFinset ∧ scalarExact js = R := by
  simp [scalarExact?,LongScalar.Common.Labels,Nat.succ_le_iff]

theorem scalarExact_reject : scalarExact? n js = none ↔
    ∃ j ∈ js, j = 0 ∨ n < j := by
  rw [← scalar_reject]
  simp [scalarExact?,scalar?]

theorem scalarExact_correct (he : n+2 < e) (k : Subfield ℂ)
    (hv : LongScalar.Common.Labels n js.toFinset) :
    Correct k (Projection.vertices k n e) (LongScalar.Exact.family he js.toFinset)
      (scalarExact js) := by
  simp only [scalarExact]
  split
  next hb =>
    have hd := LongScalar.Exact.dimension he hv hb
    split
    next h₂ =>
      obtain ⟨a,ha,heq⟩ := LongScalar.Exact.small he hv h₂
      rw [h₂] at hd
      exact ⟨le_rfl,by decide,by rw [heq,Set.encard_singleton,Nat.cast_one],
        by rw [heq]; exact Set.singleton_subset_iff.mpr (ha.extend k),hd⟩
    next h₂ =>
      have hf := LongScalar.Exact.large he k hv (by omega)
      obtain ⟨q⟩ := hf
      have hi := (Set.infinite_coe_iff.mp (q.infinite_iff.mpr inferInstance)).mono
        Set.inter_subset_left
      exact ⟨by omega,(LongScalar.Exact.constructible he hv).continuum hi,⟨q⟩,hd⟩
  next he' =>
    exact Set.not_nonempty_iff_eq_empty.mp (mt (LongScalar.Exact.nonempty he).mp he')

theorem scalar_exact_input (he : n+2 < e) (k : Subfield ℂ) (hR : scalarExact? n js = some R) :
    Correct k (Projection.vertices k n e) (LongScalar.Exact.family he js.toFinset) R := by
  obtain ⟨hv,rfl⟩ := scalarExact_ok.mp hR
  exact scalarExact_correct he k hv

end FiniteHilbert.SourceQuery
