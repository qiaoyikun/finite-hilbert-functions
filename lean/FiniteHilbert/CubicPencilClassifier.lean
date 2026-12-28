import FiniteHilbert.CubicPencilInput

/-!
# The classifier accepts exactly the rank-two matrices

An accepted label realizes both rows as given, with generators
and two coordinates on the third layer of its local algebra.
-/
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil


namespace Input

variable {x : Input} {l : Label} {X : Classes H}

theorem classify_none : x.classify = none ↔ ¬ FullRank x.r.cast x.s.cast := by
  rw [classify,Option.map_eq_none_iff,TerminalQuartic.Input.classify_none,cast_quartic,full_iff,
    not_ne_iff]
  rfl

theorem classify_correct (h : HasRows X.out.val x.r.cast x.s.cast) :
    ∃ l, x.classify = some l ∧ X = diagram l.vertex := by
  have hp : Has X.out.val x.point := (rows_iff X.out.property).mp h
  have hu := project_has hp
  rw [← cast_quartic] at hu
  obtain ⟨u,hc,he⟩ := TerminalQuartic.Input.classify_correct hu
  refine ⟨lift u x.parameter,by simp [classify,hc],?_⟩
  have hr := readback hp
  rw [he,OrderIso.symm_apply_apply] at hr
  rw [lift_vertex,cast_parameter,hr]

theorem classify_iff : x.classify = some l ↔
    HasRows (diagram l.vertex).out.val x.r.cast x.s.cast := by
  constructor
  · intro he
    have hr : FullRank x.r.cast x.s.cast := by
      by_contra hn
      rw [classify_none.mpr hn] at he
      contradiction
    have hv : x.point.valid := ⟨(full_iff _ _).mp hr,plucker _ _⟩
    obtain ⟨Y,hy,_⟩ := exists_unique hv
    have h := (rows_iff Y.out.property).mpr (show Has Y.out.val (tag x.r.cast x.s.cast) from hy)
    obtain ⟨m,hm,he'⟩ := classify_correct h
    have ht := Option.some.inj (hm.symm.trans he)
    rwa [← ht,← he']
  intro h
  obtain ⟨m,hm,he⟩ := classify_correct h
  exact hm.trans (congrArg _ (Label.injective (diagram.injective he)).symm)

theorem realizes_iff : HasRows X.out.val x.r.cast x.s.cast ↔
    ∃ l, x.classify = some l ∧ X = diagram l.vertex := by
  refine ⟨classify_correct,?_⟩
  rintro ⟨l,h,rfl⟩
  exact classify_iff.mp h

theorem same_class {y : Input} (hx : FullRank x.r.cast x.s.cast) :
    x.classify = y.classify ↔
      ∃ X : Classes H, HasRows X.out.val x.r.cast x.s.cast ∧ HasRows X.out.val y.r.cast y.s.cast := by
  constructor
  · intro he
    cases h : x.classify with
    | none => exact (classify_none.mp h hx).elim
    | some l => exact ⟨_,classify_iff.mp h,classify_iff.mp (he.symm.trans h)⟩
  rintro ⟨X,hX,hY⟩
  obtain ⟨l,hl,rfl⟩ := classify_correct hX
  exact hl.trans (classify_iff.mpr hY).symm

end Input

end FiniteHilbert.BinaryPencil
