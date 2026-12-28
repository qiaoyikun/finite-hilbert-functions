import FiniteHilbert.TupleCodes
import FiniteHilbert.FiniteCoefficients

/-!
# Ranks on a prescribed pattern

A tuple on one of these sections realizes the minimum joint rank
of its classes. Its code gives the same minimum and describes
all the levels that occur, even over an uncountable base.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}
  {k : Subfield ℂ}

variable {T : Set (Tables H n)} {r : ℕ}

theorem parameters_available (k : Subfield ℂ) (x : Fin n → Classes H) :
    Available k (parameters k x) := by
  rw [← tupleCode_rank]
  exact trSize_available k (Set.finite_range _)

/-- A constructible section meeting each tuple of classes only finitely often. -/
abbrev Cut (k : Subfield ℂ) (P : (Fin n → Classes H) → Prop) (T : Set (Tables H n)) :=
  Section k (changes H n) (tuples P) T

theorem cut_rank (ht : Cut k P T) {x : Fin n → Classes H} {z : Tables H n}
    (hz : z ∈ T) (hx : Represents z x) :
    parameters k x = trSize k (Set.range z) := by
  refine le_antisymm (((represents_over k x _).mp ⟨z,hx,rfl⟩).1.1) ?_
  obtain ⟨y,hy,he⟩ := (represents_over k x (parameters k x)).mpr
    ⟨⟨le_rfl,Nat.le_add_right _ _⟩,parameters_available k x⟩
  exact (ht.minimal (invariant k H n) hz ((hx.orbit _).mpr hy)).trans_eq he

theorem cut_through (hp : Testable P) (hs : Preserved k P)
    {x : Fin n → Classes H} (hx : P x) :
    ∃ T, Cut k P T ∧ ∃ z ∈ T, Represents z x ∧ trSize k (Set.range z) = parameters k x := by
  let z : Tables H n := fun p ↦ lawCoordinates (rep (x p.1)).val p.2
  have hz : Represents z x := fun i ↦ encodes_rep (x i)
  obtain ⟨U,hu,w,hw,hw'⟩ := (invariant k H n).through hp.tuples_constructible hs.stable
    (tuples_closed (z := z) ⟨x,hx,hz⟩)
  have hr := (hz.orbit w).mp hw
  exact ⟨U,hu,w,hw',hr,(cut_rank hu hw' hr).symm⟩

theorem pattern_over (hp : Testable P) (hs : Preserved k P) (d : ℕ) :
    natDim d ≤ affineDim (codeSet P) ∧ Available k d ↔ (atRank k P d).Nonempty := by
  rw [hs.code_stable.dimension_iff (testable_codes.mp hp)]
  simp only [codeSet,Set.exists_mem_image,tupleCode_rank]
  rfl

theorem lower_level (hp : Testable P) (hs : Preserved k P)
    {x : Fin n → Classes H} (hx : P x) (hr : r ≤ parameters k x) :
    (atRank k P r).Nonempty := by
  obtain ⟨hd,ha⟩ := (pattern_over hp hs (parameters k x)).mpr ⟨x,hx,rfl⟩
  exact (pattern_over hp hs r).mp ⟨(natDim_le_natDim.mpr hr).trans hd,ha.mono hr⟩

/-- No gaps, even if the orbit dimensions vary from tuple to tuple. -/
theorem pattern_spectrum (hp : Testable P) (hs : Preserved k P) (hn : ∃ x, P x) :
    ∃ r, ∀ d, (atRank k P d).Nonempty ↔ d ≤ r := by
  obtain ⟨y,hy⟩ := hn
  obtain ⟨m,hm⟩ := Fibers.affine_nat (S := codeSet P) ⟨_,y,hy,rfl⟩
  let S := {d | (atRank k P d).Nonempty}
  have hb : BddAbove S :=
    ⟨m,fun d hd ↦ natDim_le_natDim.mp (((pattern_over hp hs d).mpr hd).1.trans_eq hm)⟩
  have he : S.Nonempty := ⟨_,y,hy,rfl⟩
  obtain ⟨x,hx,hd⟩ := Nat.sSup_mem he hb
  exact ⟨sSup S,fun _ ↦ ⟨fun h ↦ le_csSup hb h,fun h ↦ lower_level hp hs hx (h.trans_eq hd.symm)⟩⟩

end FiniteHilbert.Diagrams
