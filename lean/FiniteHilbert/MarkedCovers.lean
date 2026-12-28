import FiniteHilbert.MarkedLevels

/-! Every outgoing cover lifts from every allowed mark. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

open FiniteHilbert.LongScalar
variable {H : HF} (D : Diagram H d) (he : n+2 < e)

variable (hn : n < d) {x y : Punctured he}

variable {B : Classes H}

theorem many_children (hr : r ≤ n) (hu : ¬Constant u)
    (h : x.val = LongScalar.algebra (lower n) he.le u) :
    B ⋖ forget D he hn x ↔ ∃ j ∈ exponents u, B = D.twoPoint (smaller d j) := by
  obtain ⟨v,hv,hc,hs⟩ := project_of_eq D he hn h hr
  have hp := positive hu
  have hd := distinct_pos hp u
  have ht : 3 ≤ distinct v := by
    have := mt (BinaryForms.constant_iff hp).mpr hu
    omega
  rw [hv]
  change B ∈ Flags.children (D.map v) ↔ _
  rw [D.children_many ht,hs,Finset.coe_image,Set.image_image]
  exact exists_congr fun _ ↦ and_congr Iff.rfl eq_comm

theorem two_children (hj : 0 < j) (hl : j ≤ n) (h : x.val = monoClass (lower n) he.le j) :
    B ⋖ forget D he hn x ↔ B = D.one := by
  obtain ⟨v,rfl⟩ := D.onto B
  rw [forget_power D he hn hj hl h,Diagram.twoPoint,← Arrow,D.arrow,
    pair_count (valid_smaller hj (hl.trans_lt hn)),D.one_iff (by omega)]
  simp

theorem lift_cover (x : Punctured he) (B : Classes H) :
    B ⋖ forget D he hn x ↔ ∃ y : Punctured he, y ⋖ x ∧ forget D he hn y = B := by
  rcases strata (lower n) he x.val with ho|h|⟨j,hj,hl,h⟩|⟨r,u,hr,hu,h⟩
  · exact (x.property ho).elim
  · constructor
    · rw [forget_constant D he hn h]
      exact fun hh ↦ (hh.lt.not_ge (D.bot (by omega) _)).elim
    rintro ⟨y,hy,_⟩
    rw [punctured_cover,h,covers_constant (lower n) he] at hy
    exact (y.property hy).elim
  · rw [two_children D he hn hj hl h]
    constructor
    · rintro rfl
      refine ⟨⟨_,mono_ne (lower n) he (Nat.zero_le _)⟩,?_,forget_constant D he hn rfl⟩
      rw [punctured_cover,h,covers_mono (lower n) he hl hj]
    rintro ⟨y,hy,rfl⟩
    rw [punctured_cover,h,covers_mono (lower n) he hl hj] at hy
    exact forget_constant D he hn hy
  rw [many_children D he hn hr hu h]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hp,hl⟩ := exponent_bounds (positive hu) hj
    refine ⟨⟨_,mono_ne (lower n) he (hl.trans hr)⟩,?_,forget_power D he hn hp (hl.trans hr) rfl⟩
    rw [punctured_cover,h,LongScalar.covers (lower n) he hr hu]
    exact ⟨j,hj,rfl⟩
  rintro ⟨y,hy,rfl⟩
  rw [punctured_cover,h,LongScalar.covers (lower n) he hr hu] at hy
  obtain ⟨j,hj,heq⟩ := hy
  obtain ⟨hp,hl⟩ := exponent_bounds (positive hu) hj
  exact ⟨j,hj,forget_power D he hn hp (hl.trans hr) heq⟩

end FiniteHilbert.BinaryForms.Marked
