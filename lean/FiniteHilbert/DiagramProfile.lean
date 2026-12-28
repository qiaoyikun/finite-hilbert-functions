import FiniteHilbert.DiagramLanguage

noncomputable section
open HilbertModality FirstOrder FirstOrder.Language
namespace FiniteHilbert.Diagrams

variable {H : HF} {x y : Classes H}

private def ltFormula {α : Type*} (x y : α) : language.Formula α :=
  Relations.formula₂ (L := language) Symbol.le (.var x) (.var y) ⊓
    ((Term.var x).equal (Term.var y)).not

private theorem ltFormula_realize {α : Type*} (x y : α) (v : α → Classes H) :
    (ltFormula x y).Realize v ↔ v x < v y := by
  rw [ltFormula,Formula.realize_inf,Formula.realize_rel₂]
  change v x ≤ v y ∧ v x ≠ v y ↔ _
  exact lt_iff_le_and_ne.symm

/-- The candidates have dimension j and exactly the same strict lower
set as the parameter. -/
def profileFormula (j : ℕ) : language.Formula (Unit ⊕ Unit) :=
  Relations.formula₁ (L := language) (Symbol.dimension j) (.var (.inr ())) ⊓
    Formula.iAlls Unit ((ltFormula (.inr ()) (.inl (.inr ()))).iff
      (ltFormula (.inr ()) (.inl (.inl ()))))

theorem profile_realize (j : ℕ) : (profileFormula j).Realize
    (Sum.elim (fun _ ↦ y) (fun _ ↦ x)) ↔
    orbitDimension x = j ∧ Set.Iio x = Set.Iio y := by
  rw [profileFormula,Formula.realize_inf,Formula.realize_rel₁,Formula.realize_iAlls]
  refine and_congr Iff.rfl ?_
  simp only [Formula.realize_iff,ltFormula_realize]
  exact ⟨fun h ↦ Set.ext (fun b ↦ h (fun _ ↦ b)),
    fun he b ↦ Set.ext_iff.mp he (b ())⟩

end FiniteHilbert.Diagrams
