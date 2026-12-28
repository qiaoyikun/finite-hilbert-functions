import FiniteHilbert.WeightLabels

/-! Pair the support inside each multiplicity block. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

def EvenWeights (u : Vec d) := ∀ m, Even (weightCount u m)

abbrev Pairs (u : Vec d) := Σ c : Fin (d+1), Fin (weightCount u c.val / 2)

theorem EvenWeights.pairs (h : EvenWeights u) :
    ∃ e : Pairs u × Bool ≃ Set.range u,
      ∀ p b, weightLabel u (e (p,b)) = p.fst := by
  let n (c : Fin (d+1)) := Fin (weightCount u c.val / 2)
  have he (c : Fin (d+1)) :
      Nonempty (n c × Bool ≃ {z : Set.range u // weightLabel u z = c}) := by
    apply Finite.card_eq.mp
    rw [Nat.card_prod,Nat.card_fin,label_count,Nat.card_eq_fintype_card,Fintype.card_bool]
    obtain ⟨r,hr⟩ := h c.val
    omega
  let f (c : Fin (d+1)) := (he c).some
  refine ⟨((Equiv.sigmaProdDistrib n Bool).trans (Equiv.sigmaCongrRight f)).trans
    (Equiv.sigmaFiberEquiv (weightLabel u)),?_⟩
  rintro ⟨c,i⟩ b
  exact (f c (i,b)).property

end FiniteHilbert.BinaryForms.Ordered
