import FiniteHilbert.MarkedAppend
import FiniteHilbert.MarkedDiagram

/-! An affine vertex records a projective configuration and a mark. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

open FiniteHilbert.LongScalar
variable {H : HF} (D : Diagram H d) (he : n+2 < e)

theorem lower (n : ℕ) : 2 ≤ n+2 := by omega

abbrev Space (n e : ℕ) := Classes (LongScalar.hilbert (n+2) e)

def chart (he : n+2 < e) (v : Vec d) (i : Fin d) : Space n e :=
  atPolynomial (lower n) he.le (polynomial v (v i))

def Eligible (n : ℕ) (v : Vec d) (i : Fin d) := d-n ≤ mult v i

theorem eligible (i : Fin d) :
    Eligible n v i ↔ (polynomial v (v i)).natDegree ≤ n := by
  unfold Eligible
  have := degree v i
  omega

theorem chart_ne {i : Fin d} (hi : Eligible n v i) :
    chart he v i ≠ origin (lower n) he.le :=
  mt (at_origin_iff (lower n) he ((eligible i).mp hi)).mp (nonzero _ _)

theorem chart_eq {w : Vec d} {i j : Fin d} (hi : Eligible n v i) (hj : Eligible n w j) :
    chart he v i = chart he w j ↔ vector v i = vector w j :=
  (atPolynomial_eq (lower n) he ((eligible i).mp hi) ((eligible j).mp hj)).trans vector_eq.symm

def Above (D : Diagram H d) (he : n+2 < e) (x : Space n e) (A : Classes H) : Prop :=
  ∃ (v : Vec d) (i : Fin d), Eligible n v i ∧ x = chart he v i ∧ A = D.map v

variable {x y : Space n e} {A B : Classes H} {D he}

theorem Above.nonzero (h : Above D he x A) : x ≠ origin (lower n) he.le := by
  obtain ⟨v,i,hi,rfl,_⟩ := h
  exact chart_ne he hi

theorem Above.unique (ha : Above D he x A) (hb : Above D he x B) : A = B := by
  obtain ⟨v,i,hi,rfl,rfl⟩ := ha
  obtain ⟨w,j,hj,h,rfl⟩ := hb
  exact (compare D i).mpr ⟨j,(chart_eq he hi hj).mp h⟩

theorem Above.over (h : Above D he x (D.map v)) :
    ∃ i, Eligible n v i ∧ x = chart he v i := by
  obtain ⟨w,j,hj,rfl,heq⟩ := h
  obtain ⟨i,hi⟩ := (compare D j).mp heq.symm
  have hv : Eligible n v i := (show d-n ≤ mult w j from hj).trans_eq (same_mult hi)
  exact ⟨_,hv,(chart_eq he hj hv).mpr hi⟩



variable (D he)

theorem project (hn : n < d) (hr : r ≤ n) (u : Vec r) :
    ∃ v : Vec d, Above D he (LongScalar.algebra (lower n) he.le u) (D.map v) ∧
      distinct v = distinct u + 1 ∧ sizes v = (exponents u).image (smaller d) := by
  obtain ⟨v,i,h,hm,hc,hs⟩ := attach_exists (hr.trans_lt hn) u
  have hi : Eligible n v i := by unfold Eligible; omega
  refine ⟨v,⟨v,i,hi,?_,rfl⟩,hc,hs⟩
  exact ((atPolynomial_eq (lower n) he ((eligible i).mp hi) (by simpa using hr)).mpr h).symm

theorem above_iff (hn : n < d) :
    (∃ A, Above D he x A) ↔ x ≠ origin (lower n) he.le := by
  refine ⟨fun ⟨_,h⟩ ↦ h.nonzero,fun hx ↦ ?_⟩
  rcases LongScalar.normal (lower n) he x with h|⟨r,hr,u,rfl⟩
  · exact (hx h).elim
  obtain ⟨v,h,_⟩ := project D he hn hr u
  exact ⟨_,h⟩

abbrev Punctured (he : n+2 < e) := {x : Space n e // x ≠ origin (lower n) he.le}

def forget (hn : n < d) (x : Punctured he) := ((above_iff D he hn).mpr x.property).choose

variable (hn : n < d)

theorem graph (x : Punctured he) (A : Classes H) :
    forget D he hn x = A ↔ Above D he x.val A := by
  have h := ((above_iff D he hn).mpr x.property).choose_spec
  exact ⟨fun e ↦ e ▸ h,fun g ↦ h.unique g⟩

theorem image_iff (v : Vec d) :
    D.map v ∈ Set.range (forget D he hn) ↔ ∃ i, Eligible n v i := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨i,hi,_⟩ := ((graph D he hn x _).mp h).over
    exact ⟨i,hi⟩
  rintro ⟨i,hi⟩
  exact ⟨⟨_,chart_ne he hi⟩,(graph D he hn _ _).mpr ⟨v,i,hi,rfl,rfl⟩⟩



theorem surjective (hs : n+1 = d) : Function.Surjective (forget D he ((Nat.lt_succ_self n).trans_eq hs)) := by
  intro A
  obtain ⟨v,rfl⟩ := D.onto A
  rw [← Set.mem_range, image_iff]
  let i : Fin d := ⟨0,by omega⟩
  exact ⟨i,by unfold Eligible; have := mult_pos v i; omega⟩

end FiniteHilbert.BinaryForms.Marked
