import FiniteHilbert.AlgebraicDiagram
import FiniteHilbert.AlgebraicNeighbours
import FiniteHilbert.UniformValency

/-!
# Intrinsic covers and valencies on the algebraic subdiagram

The inherited arrow relation agrees with taking covers anew on
the induced partial order. Both valencies are unchanged as extended
natural numbers.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {k : Subfield ℂ} {a b : Classes H}

theorem algebraic_between (ha : count k a = 0) (hb : count k b = 0)
    (hn : (Set.Ioo b a).Nonempty) : ∃ c ∈ Set.Ioo b a, count k c = 0 := by
  let x : Bool → Classes H := fun i ↦ if i then a else b
  obtain ⟨B,hf,hB,he⟩ := parameters_for_tuple (k := k) x (by rintro (_|_); exact hb; exact ha)
  have hc : Constructible (Set.Ioo b a) :=
    (constructible_above b).inter ((strict_specialization_graph H).section_right a)
  have hs : FixedFamily k B (Set.Ioo b a) := by
    intro σ hσ c h
    have h1 : twistOrder σ H b = b := he σ hσ false
    have h2 : twistOrder σ H a = a := he σ hσ true
    exact ⟨lt_of_eq_of_lt h1.symm ((twistOrder σ H).strictMono h.1),
      lt_of_lt_of_eq ((twistOrder σ H).strictMono h.2) h2⟩
  exact hs.algebraic_witness hf hB hc hn

theorem arrow_iff (x y : algebraic k H) : Arrow x y ↔ Arrow x.val y.val := by
  constructor
  · intro h
    refine ⟨h.1,fun c h1 h2 ↦ ?_⟩
    obtain ⟨z,⟨hzy,hxz⟩,hz⟩ := algebraic_between (k := k) x.property y.property ⟨c,h1,h2⟩
    exact h.2 (c := ⟨z,hz⟩) hzy hxz
  exact fun h ↦ ⟨h.1,fun c ↦ h.2 (c := c.val)⟩

def neighboursEquiv (x : algebraic k H) (s : Bool) :
    {y : algebraic k H // if s then Arrow y x else Arrow x y} ≃
    {y : Classes H // (if s then Arrow y x.val else Arrow x.val y) ∧ count k y = 0} where
  toFun y := ⟨y.val.val,by
    have h := y.property
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte,arrow_iff] at h ⊢ <;> exact h,
    y.val.property⟩
  invFun y := ⟨⟨y.val,y.property.2⟩,by
    have h := y.property.1
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte,arrow_iff] at h ⊢ <;> exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem valencies_eq (x : algebraic k H) :
    ({y : algebraic k H | Arrow y x}.encard,{y : algebraic k H | Arrow x y}.encard) =
      valencies x.val := by
  obtain ⟨h1,h2⟩ := algebraic_valencies (k := k) (a := x.val) x.property
  exact Prod.ext ((ENat.card_congr (neighboursEquiv x true)).trans h1)
    ((ENat.card_congr (neighboursEquiv x false)).trans h2)

end FiniteHilbert.Diagrams
