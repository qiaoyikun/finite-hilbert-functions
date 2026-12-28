import FiniteHilbert.FlagCardinality
import FiniteHilbert.FlagLengths
import FiniteHilbert.FlagPredicate
import FiniteHilbert.JointImage
import FiniteHilbert.PatternLevels

/-!
# Maximal chains of fixed length on infinite loci

The parameter count belongs to the underlying set of vertices.
The order is used only to test the incidence condition and identify
the set with its unique increasing enumeration.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Diagrams
namespace FiniteHilbert.Flags

variable {H : HF} {d r : ℕ}

def rank (k : Subfield ℂ) (s : Flag (Classes H)) :=
  jointRank k id (s : Set (Classes H))

abbrev Level (k : Subfield ℂ) (H : HF) (d r : ℕ) :=
  {s : Sized (Classes H) (d+1) // rank k s.val = r}

theorem rank_zero (k : Subfield ℂ) (s : Flag (Classes H)) :
    rank k s = 0 ↔ ∀ x ∈ s, count k x = 0 :=
  jointRank_zero_iff k id (finite s)

def enumeration (k : Subfield ℂ) (H : HF) (d r : ℕ) :
    Level k H d r ≃ atRank k (FullPath (P := Classes H) (d := d)) r := by
  refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter FullPath
    (fun x ↦ parameters k x = r))
  refine Equiv.subtypeEquiv (pathEquiv (Classes H) d).symm fun s ↦ ?_
  change rank k s.val = r ↔ parameters k ((pathEquiv (Classes H) d).symm s).val = r
  rw [rank,← range_pathEquiv s,jointRank_range,parameters]

theorem length_continuum (h : Infinite (Sized (Classes H) (d+1))) :
    Nonempty (Sized (Classes H) (d+1) ≃ ℂ) := by
  let e := pathEquiv (Classes H) d
  obtain ⟨g⟩ := Testable.continuum (testable H d) (e.infinite_iff.mpr h)
  exact ⟨e.symm.trans g⟩

theorem length_dichotomy (H : HF) (d : ℕ) :
    Finite (Sized (Classes H) (d+1)) ∨ Nonempty (Sized (Classes H) (d+1) ≃ ℂ) :=
  or_iff_not_imp_left.mpr fun h ↦ length_continuum (not_finite_iff_infinite.mp h)

theorem some_length_continuum (hi : Infinite (Classes H)) :
    ∃ d, Nonempty (Sized (Classes H) (d+1) ≃ ℂ) := by
  obtain ⟨d,hd⟩ := infinite_length hi
  exact ⟨d,length_continuum hd⟩


theorem lengths_finite (H : HF) : {d | HasLength (Classes H) d}.Finite := by
  refine (Set.finite_Iic (Set.range (orbitDimension (H := H))).ncard).subset ?_
  intro d hd
  obtain ⟨s,hs⟩ := (sized_iff (Classes H) d).mpr hd
  exact (Nat.le_succ d).trans (hs.ge.trans (size_bound s))

variable (k : Subfield ℂ)

theorem level_spectrum (hd : HasLength (Classes H) d) :
    ∃ m, ∀ i, Nonempty (Level k H d i) ↔ i ≤ m := by
  have hn := (pathEquiv (Classes H) d).nonempty_congr.mpr ((sized_iff _ _).mpr hd)
  obtain ⟨f,hf⟩ := hn
  obtain ⟨m,hm⟩ := pattern_spectrum (testable H d) (preserved k H d) ⟨f,hf⟩
  exact ⟨m,fun i ↦ ((enumeration k H d i).nonempty_congr.trans Set.nonempty_coe_sort).trans (hm i)⟩

theorem level_continuum (hr : 0 < r) (hn : Nonempty (Level k H d r)) :
    Nonempty (Level k H d r ≃ ℂ) := by
  let e := enumeration k H d r
  obtain ⟨g⟩ := positive_continuum (preserved k H d) hr
    (Set.nonempty_coe_sort.mp (e.nonempty_congr.mp hn))
  exact ⟨e.trans g⟩

theorem level_algebraic_over (h : Infinite (Sized (Classes H) (d+1))) :
    Nonempty (Level k H d 0 ≃ k) := by
  obtain ⟨g⟩ := Diagrams.zero_over (testable H d) (preserved k H d)
    ((pathEquiv (Classes H) d).infinite_iff.mpr h)
  exact ⟨(enumeration k H d 0).trans g⟩

theorem level_over (H : HF) (d r : ℕ) :
    Nonempty (Level k H d r) ↔
      natDim r ≤ affineDim (codeSet (FullPath (P := Classes H) (d := d))) ∧ Available k r := by
  rw [(enumeration k H d r).nonempty_congr,Set.nonempty_coe_sort,
    pattern_over (testable H d) (preserved k H d)]

theorem level_one_iff :
    Nonempty (Level k H d 1) ↔ Infinite (Sized (Classes H) (d+1)) ∧ Available k 1 := by
  rw [(enumeration k H d 1).nonempty_congr,Set.nonempty_coe_sort,
    rank_one_iff (testable H d) (preserved k H d),(pathEquiv (Classes H) d).infinite_iff]

variable [Countable k]

theorem level_algebraic (h : Infinite (Sized (Classes H) (d+1))) :
    Nonempty (Level k H d 0 ≃ ℕ) := by
  obtain ⟨e⟩ := level_algebraic_over k h
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

theorem infinite_iff_level_one :
    Infinite (Sized (Classes H) (d+1)) ↔ Nonempty (Level k H d 1) := by
  rw [level_one_iff,and_iff_left (available_countable k 1)]

end FiniteHilbert.Flags
