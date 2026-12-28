import FiniteHilbert.SampleArrow
import FiniteHilbert.ArrowDimension

/-!
# Testing arrow dimension on one finite diagram

In the one-parameter case the arrow relation has dimension two
exactly when the sample has a cross-fibre arrow. Otherwise all
infinite valencies are confined to finitely many exceptional fibres.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters.LinearParameters

open Plane

variable {H : HF} {p : LinearParameters H 1} {x : ℂ}

theorem PairRule.finite_away (R : PairRule p) (ha : ¬ R.sampleArrow)
    (hx : x ∉ exceptional R.g) (a : p.atValue x) :
    Finite (Targets a.val) ∧ Finite (Sources a.val) := by
  have hf := p.finite_values (partners_finite hx)
  constructor
  · apply Set.finite_coe_iff.mpr
    apply hf.subset
    intro b hb
    have he := R.all_on_curve.mp ha a.val b hb
    rwa [scalar_at a.property] at he
  apply Set.finite_coe_iff.mpr
  apply hf.subset
  intro b hb
  have he := R.all_on_curve.mp ha b a.val hb
  rw [scalar_at a.property,R.good.symm] at he
  exact he

theorem PairRule.finitely_many (R : PairRule p) (ha : ¬ R.sampleArrow) :
    {a : Classes H | Infinite (Targets a) ∨ Infinite (Sources a)}.Finite := by
  apply (p.finite_values R.good.finite).subset
  intro a h
  by_contra hx
  obtain ⟨ht,hs⟩ := R.finite_away ha hx ⟨a,p.mem_atValue a⟩
  exact h.elim (fun hi ↦ not_finite_iff_infinite.mpr hi ht)
    (fun hi ↦ not_finite_iff_infinite.mpr hi hs)

theorem PairRule.infinite_iff (R : PairRule p) :
    {a : Classes H | Infinite (Targets a)}.Infinite ↔ R.sampleArrow := by
  constructor
  · intro hi
    by_contra hn
    exact hi ((R.finitely_many hn).subset fun _ h ↦ Or.inl h)
  intro ha hf
  obtain ⟨x,hx⟩ := (R.good.finite.union (hf.image (scalar H p.rows))).exists_notMem
  obtain ⟨a,hia⟩ := (R.records_infinite ha (fun hu ↦ hx (Or.inl hu))).1
  exact hx (Or.inr ⟨a.val,hia,scalar_at a.property⟩)

theorem PairRule.dimension_two (R : PairRule p) :
    arrowDimension H = natDim 2 ↔ R.sampleArrow :=
  (arrow_two_targets ((linearParameters_iff H 1).mp ⟨p⟩)).trans R.infinite_iff

theorem PairRule.dimension_one (R : PairRule p) (hm : ModalityExactly H 1) :
    arrowDimension H = natDim 1 ↔ ¬ R.sampleArrow := by
  rw [← R.dimension_two]
  refine ⟨fun h₁ h₂ ↦ ?_,fun h ↦ (arrow_dichotomy hm).resolve_right h⟩
  have h := h₂.symm.trans h₁
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (natDim_le_natDim.mp h.le)

theorem PairRule.sources_iff (R : PairRule p) :
    {a : Classes H | Infinite (Sources a)}.Infinite ↔ R.sampleArrow :=
  (arrow_two_sources ((linearParameters_iff H 1).mp ⟨p⟩)).symm.trans R.dimension_two

end FiniteHilbert.Parameters.LinearParameters
