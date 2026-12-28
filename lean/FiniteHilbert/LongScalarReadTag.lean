import FiniteHilbert.LongScalarTag
import FiniteHilbert.LongScalarOrder

/-! Relating the effective tags to the four levels of the actual poset. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {n r l d e i j : ℕ} {a b : ℕ → K}

open FiniteHilbert.BinaryForms
variable {hd : 2 ≤ d} {hl : d < e} {A B : Classes (hilbert d e)} {S T : Tag}


inductive Describes (hd : 2 ≤ d) (hl : d < e) : Tag → Classes (hilbert d e) → Prop
  | zero : Describes hd hl .zero (origin hd hl.le)
  | power {j : ℕ} (hj : j ≤ d-2) : Describes hd hl (.power j) (monoClass hd hl.le j)
  | many {r : ℕ} {u : Vec r} (hr : r ≤ d-2) (hu : ¬Constant u) :
      Describes hd hl (.many (exponents u)) (algebra hd hl.le u)

theorem single_iff {u : Vec r} : distinct u ≤ 1 ↔ Constant u := by
  rcases Nat.eq_zero_or_pos r with rfl|hp
  · exact ⟨fun _ i ↦ Fin.elim0 i,fun _ ↦ (distinct_le u).trans (Nat.zero_le _)⟩
  rw [constant_iff hp]
  exact ⟨fun h ↦ le_antisymm h (distinct_pos hp u),fun h ↦ h.le⟩

open Polynomial

theorem profile_correct (hd : 2 ≤ d) (hl : d < e) {p : ℂ[X]} (h : Reads φ (d-2) a p) :
    Describes hd hl (profile (d-2) a).tag (atPolynomial hd hl.le p) := by
  rw [Profile.tag]
  by_cases hp : p = 0
  · rw [if_pos ((zero_read h).mpr hp),hp]
    exact .zero
  obtain ⟨u,hu⟩ := factorize hp
  have hh : atPolynomial hd hl.le p = algebra hd hl.le u := by
    refine Eq.symm ((atPolynomial_eq hd hl (p := split u)
      (by simpa using h.bound) h.bound).mpr ?_)
    exact ⟨0,1,p.leadingCoeff,one_ne_zero,leadingCoeff_ne_zero.mpr hp,
      fun z ↦ by simpa only [zero_add,one_mul,eval_mul,eval_C] using congrArg (eval z) hu⟩
  have he : (profile (d-2) a).distinct = distinct u := distinct_read h hp hu
  rw [if_neg (mt (zero_read h).mp hp),he,degree_read h,indices_read h hp hu rfl,hh]
  split
  · rename_i hs
    rw [(mono_eq hd hl h.bound h.bound).mpr ⟨rfl,single_iff.mp hs⟩]
    exact .power h.bound
  exact .many h.bound (mt single_iff.mpr ‹_›)

end FiniteHilbert.LongScalar
