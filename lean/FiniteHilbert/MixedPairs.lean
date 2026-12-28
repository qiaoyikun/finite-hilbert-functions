import FiniteHilbert.PairDiagrams
import FiniteHilbert.SingleParameter

/-!
# Comparisons between an algebraic and a transcendental fibre

Every generic pair admits both orientations of a mixed sample.
This makes the counting inequalities along specializations effective
even when the original two parameters have the same rank.
-/

noncomputable section
open HilbertModality FiniteHilbert.Diagrams
namespace FiniteHilbert.Parameters.LinearParameters

open Plane

variable {H : HF} {p : LinearParameters H 1} {x y : ℂ} {a : Classes H}

theorem scalar_finite (p : LinearParameters H 1) (t : ℂ) :
    {a | scalar H p.rows a = t}.Finite := by
  simpa only [scalar_fibre] using p.finite (fun _ ↦ t)

theorem scalar_at (ha : a ∈ p.atValue x) : scalar H p.rows a = x :=
  congrFun (show p.project a = fun _ ↦ x from ha) 0

theorem zero_at {k : Subfield ℂ} (ha : a ∈ p.atValue x) (hx : IsAlgebraic k x) :
    count k a = 0 :=
  (scalar_zero_iff p.scalar_finite k _).mpr ((scalar_at ha).symm ▸ hx)

theorem one_at {k : Subfield ℂ} (ha : a ∈ p.atValue x) (hx : Transcendental k x) :
    count k a = 1 :=
  (scalar_one_iff p.scalar_finite k _).mpr ((scalar_at ha).symm ▸ hx)

theorem PairRule.mixed (R : PairRule p) :
    ∃ u v : ℂ, IsAlgebraic (⊥ : Subfield ℂ) u ∧ Transcendental (⊥ : Subfield ℂ) v ∧
      value R.g u v ≠ 0 ∧ value R.g v u ≠ 0 := by
  letI := prime_countable
  let u : ℂ := R.a
  have hu : u ∉ exceptional R.g := fun h ↦ R.sample.2.2.2 (h R.b)
  obtain ⟨v,hv⟩ := (available_succ_iff (Set.finite_singleton u)).mp (available_countable ⊥ _)
  have he : value R.g u v ≠ 0 := fun h ↦
    hv ((mem_field_iff ⊥).mpr (partner_algebraic hu h))
  refine ⟨u,v,(mem_algebraic_iff ⊥).mp (natCast_mem (fieldOf ⊥ ∅) R.a),?_,he,
    (R.good.symm _ _).trans_ne he⟩
  exact fun h ↦ hv (fieldOf_mono ⊥ (Set.empty_subset _) ((mem_algebraic_iff ⊥).mpr h))

theorem PairRule.transfer (R : PairRule p) (hxy : value R.g x y ≠ 0)
    {u v : ℂ} (huv : value R.g u v ≠ 0) :
    ∃ (e : Anchored (p.atValue x) (p.atValue u)) (f : Anchored (p.atValue y) (p.atValue v)),
      ∀ a b, ((f.iso b).val ≤ (e.iso a).val ↔ b.val ≤ a.val) ∧
        (Arrow (e.iso a).val (f.iso b).val ↔ Arrow a.val b.val) := by
  obtain ⟨e⟩ := R.compare hxy huv
  let q (j : Bool) (_ : Fin 1) := j
  let E := p.restrict_named q (u := pair x y) (v := pair u v) e
  refine ⟨E false,E true,fun a b ↦ ?_⟩
  exact ⟨(e.cross (i := .inl true) (j := .inl false) b a).1,
    (e.cross (i := .inl false) (j := .inl true) a b).2⟩

end FiniteHilbert.Parameters.LinearParameters
