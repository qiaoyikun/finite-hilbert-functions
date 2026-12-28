import FiniteHilbert.MarkedDimensions
import FiniteHilbert.ModuliComparison
import FiniteHilbert.MarkedConjugates
import FiniteHilbert.LongScalarConjugation

/-! Conjugating commutes with marking and forgetting. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

open FiniteHilbert.LongScalar
variable {H : HF} (D : Diagram H d) (he : n+2 < e)

open FiniteHilbert.Parameters
variable {x : Space n e} {A : Classes H} (k : Subfield ℂ)

def Equivariant (D : Diagram H d) :=
  ∀ (σ : ℂ ≃+* ℂ) (v : Vec d), twistOrder σ H (D.map v) = D.map (σ ∘ v)

theorem relation_equivariant (h : 2 ≤ d) : Equivariant (relationDiagram h) :=
  fun σ ↦ twist σ h

theorem output_equivariant (h : 2 ≤ d) : Equivariant (outputDiagram h) :=
  fun σ ↦ twist_other σ h

theorem chart_twist (σ : ℂ ≃+* ℂ) (v : Vec d) (i : Fin d) :
    twistOrder σ _ (chart he v i) = chart he (σ ∘ v) i := by
  rw [chart,twist_polynomial,polynomial_map]
  rfl

variable {D he} (hD : Equivariant D)
include hD

theorem equivariant (he : n+2 < e) : InvariantRelation k (Above D he) := by
  rintro σ _ _ _ ⟨v,i,hi,rfl,rfl⟩
  refine ⟨σ ∘ v,i,?_,chart_twist he σ v i,hD σ v⟩
  unfold Eligible
  rw [mult_map]
  exact hi

theorem moduli_le (h : Above D he x A) :
    moduliField k A ≤ moduliField k x := by
  intro z hz
  apply mem_moduliField.mpr
  intro σ hσ hx
  have hr := equivariant k hD he σ hσ x A h
  rw [hx] at hr
  exact mem_moduliField.mp hz σ hσ (hr.unique h)



omit hD in
theorem finite_above (D : Diagram H d) (he : n+2 < e) (A : Classes H) :
    {x | Above D he x A}.Finite := by
  obtain ⟨v,rfl⟩ := D.onto A
  apply (Set.finite_range (chart he v)).subset
  intro y hy
  obtain ⟨i,_,h⟩ := (show Above D he y (D.map v) from hy).over
  exact ⟨i,h.symm⟩

omit hD in
def aboveEquiv (D : Diagram H d) (he : n+2 < e) (hn : n < d) (v : Vec d) :
    {x // Above D he x (D.map v)} ≃ Fibre D he hn v where
  toFun y := ⟨⟨y.val,y.property.nonzero⟩,(graph D he hn _ _).mpr y.property⟩
  invFun y := ⟨y.val.val,(graph D he hn _ _).mp y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem field_eq (h : Above D he x A) : classField k x = classField k A := by
  refine le_antisymm ((equivariant k hD he).field_le (finite_above D he A) h) ?_
  have hr : InvariantRelation k (fun B y ↦ Above D he y B) :=
    fun σ hσ B y ↦ equivariant k hD he σ hσ y B
  exact hr.field_le ((Set.finite_singleton A).subset fun _ hb ↦
    (show Above D he x _ from hb).unique h) h

theorem count_mark (h : Above D he x A) : count k x = count k A :=
  count_eq_of_field (field_eq k hD h)

theorem degree_bound (hn : n < d) (h : Above D he x (D.map v)) :
    let M := moduliField k (D.map v)
    let E := moduliExtension M x
    E.toSubfield = moduliField k x ∧ FiniteDimensional M E ∧
      Module.finrank M E ≤ (choices n v).card := by
  obtain ⟨heq,hf,hd⟩ := (equivariant k hD he).degree (finite_above D he _) h
  have hc : {y | Above D he y (D.map v)}.ncard = (choices n v).card :=
    (Set.Nat.card_coe_set_eq _).symm.trans ((Nat.card_congr (aboveEquiv D he hn v)).trans
      (fibre_card D he hn v))
  exact ⟨heq.trans (sup_eq_right.mpr (moduli_le k hD h)),hf,hd.trans_eq hc⟩

end FiniteHilbert.BinaryForms.Marked
