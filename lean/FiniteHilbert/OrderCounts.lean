import Mathlib.Order.Cover
import Mathlib.Order.Preorder.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod

/-! Counting the directed Hasse edges with the general vertex first. -/

noncomputable section
namespace FiniteHilbert

abbrev Edges (P : Type*) [PartialOrder P] := {x : P × P // x.2 ⋖ x.1}

def coverCount (P : Type*) [PartialOrder P] := Nat.card (Edges P)

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def edgeEquiv (e : P ≃o Q) : Edges P ≃ Edges Q :=
  Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) fun _ ↦ (apply_covBy_apply_iff e).symm

theorem coverCount_congr (e : P ≃o Q) : coverCount P = coverCount Q :=
  Nat.card_congr (edgeEquiv e)

theorem chain_cov {n : ℕ} (p r : Fin n) : p ⋖ r ↔ p.val + 1 = r.val := by
  constructor
  · intro h
    have hp := h.lt
    by_contra hne
    let a : Fin n := ⟨p.val + 1, by omega⟩
    exact h.2 (show p < a from Nat.lt_succ_self _) (show a < r from by
      change p.val + 1 < r.val
      omega)
  intro h
  exact ⟨by omega, fun k hk hk' ↦ by omega⟩

def chainEdges (n : ℕ) : Edges (Fin n) ≃ Fin (n-1) where
  toFun e := ⟨e.val.2, by have := (chain_cov _ _).mp e.property; omega⟩
  invFun i := ⟨(⟨i.val + 1, by omega⟩, ⟨i.val, by omega⟩), (chain_cov _ _).mpr rfl⟩
  left_inv e := Subtype.ext (Prod.ext (Fin.ext ((chain_cov _ _).mp e.property)) rfl)
  right_inv _ := rfl

@[simp] theorem chain_coverCount (n : ℕ) : coverCount (Fin n) = n-1 :=
  (Nat.card_congr (chainEdges n)).trans (Nat.card_fin _)

theorem chain_counts {n : ℕ} (e : Fin n ≃o P) :
    Nat.card P = n ∧ coverCount P = n-1 :=
  ⟨(Nat.card_congr e.symm.toEquiv).trans (Nat.card_fin n),
    (coverCount_congr e.symm).trans (chain_coverCount n)⟩

/-- All arrows in this development point towards the smaller element. -/
def Arrow (a b : P) := b ⋖ a

/-- The edge list recovers the full order for any finite poset. -/
theorem reach_iff [Finite P] (a b : P) :
    Relation.ReflTransGen Arrow a b ↔ b ≤ a := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact (show _ ⋖ _ from h).le.trans ih
  refine (wellFounded_lt (α := P)).induction (C := fun a ↦ b ≤ a →
    Relation.ReflTransGen Arrow a b) a ?_
  · intro a ih
    intro h
    rcases h.eq_or_lt with h | h
    · subst a
      exact .refl
    obtain ⟨c, hc, hmax⟩ := Finite.exists_le_maximal (p := fun x ↦ x < a) h
    have hca : c ⋖ a := ⟨hmax.1, fun k hk hk' ↦ hk.not_ge (hmax.2 hk' hk.le)⟩
    exact .head hca (ih c hmax.1 hc)

def maximaEquiv (e : P ≃o Q) : {x : P // IsMax x} ≃ {y : Q // IsMax y} :=
  Equiv.subtypeEquiv e.toEquiv fun _ ↦ e.isMax_apply.symm

def minimaEquiv (e : P ≃o Q) : {x : P // IsMin x} ≃ {y : Q // IsMin y} :=
  Equiv.subtypeEquiv e.toEquiv fun _ ↦ e.isMin_apply.symm

theorem one_min_of_bottom (x : P) (hx : ∀ y, x ≤ y) :
    Nat.card {a : P // IsMin a} = 1 := by
  have he (a : {a : P // IsMin a}) : x = a.val := a.property.eq_of_le (hx a.val)
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ Subtype.ext ((he a).symm.trans (he b))⟩, ⟨⟨x, fun {_} _ ↦ hx _⟩⟩⟩

theorem one_max_of_top (x : P) (hx : ∀ y, y ≤ x) :
    Nat.card {a : P // IsMax a} = 1 := by
  have he (a : {a : P // IsMax a}) : a.val = x := le_antisymm (hx _) (a.property (hx _))
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ Subtype.ext ((he a).trans (he b).symm)⟩, ⟨⟨x, fun {_} _ ↦ hx _⟩⟩⟩

end FiniteHilbert
