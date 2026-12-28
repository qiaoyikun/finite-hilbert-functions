import FiniteHilbert.UnmarkedDegree

/-! Every pattern not forced to descend has a representative with
real field of moduli but no real form. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

theorem real_sharp (hd : 2 ≤ d) (hs : 5 ≤ distinct u) (he : EvenWeights u) :
    ∃ v, SameBlocks u v ∧ Antipodal conjugation v ∧ TrivialSymmetry v ∧
      moduliField realBase ((relationDiagram hd).map v) = realBase ∧
      moduliField realBase ((outputDiagram hd).map v) = realBase ∧
      ¬ HasForm ℝ ((relationDiagram hd).map v) ∧ ¬ HasForm ℝ ((outputDiagram hd).map v) := by
  letI : Countable ↥(⊥ : Subfield ℂ) := prime_countable
  obtain ⟨w,hw,hi⟩ := independent_blocks (u := u) (available_countable ⊥ _)
  have hs' : 5 ≤ distinct w := hw.profile.1 ▸ hs
  have he' : EvenWeights w := by rwa [EvenWeights,← hw.profile.2]
  obtain ⟨τ,_,ha⟩ := he'.transport hi
  have hb : SameBlocks u (τ ∘ w) := by
    intro i j
    rw [Function.comp_apply,Function.comp_apply,τ.injective.eq_iff]
    exact hw i j
  have ht := (independent_symmetry hi hs').map τ
  have hm := ha.real_moduli hd
  refine ⟨_,hb,ha,ht,hm,(moduli_eq hd _ _).trans hm,ha.no_real ht ?_ hd⟩
  rw [← hb.profile.1]
  omega

theorem all_descend_iff (hd : 2 ≤ d) (u : Vec d) :
    (∀ v, SameProfile u v → ∀ k : Subfield ℂ,
      let M := moduliField k ((relationDiagram hd).map v)
      HasForm M ((relationDiagram hd).map v) ∧ HasForm M ((outputDiagram hd).map v)) ↔
    distinct u ≤ 4 ∨ ∃ m, Odd (weightCount u m) := by
  constructor
  · intro h
    by_contra! he
    have hev : EvenWeights u := fun m ↦ Nat.not_odd_iff_even.mp (he.2 m)
    obtain ⟨v,hv,_,_,hm,_,hn,_⟩ := real_sharp hd he.1 hev
    have hf := (h v hv.profile realBase).1
    rw [hm] at hf
    exact hn ((fieldRange_iff ℝ).mpr hf)
  intro h v hv k
  apply descends (hd := hd) (k := k) le_rfl
  rw [bound_one,← hv.1,← hv.2]
  exact h

end FiniteHilbert.BinaryForms.Ordered
