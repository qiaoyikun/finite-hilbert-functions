import FiniteHilbert.BottomEdgeCount

/-! Count Hasse arrows after adjoining a new bottom to an order with a least element. -/
noncomputable section
namespace FiniteHilbert.Segre.Kronecker

theorem withBot_edge {A : Type*} [PartialOrder A] {x : A} (hx : ∀ a, x ≤ a)
    (y : WithBot A) : ⊥ ⋖ y ↔ y = ↑x := by
  constructor
  · intro h
    induction y using WithBot.recBotCoe with
    | bot => exact (lt_irrefl _ h.lt).elim
    | coe y =>
      exact ((WithBot.coe_le_coe.mpr (hx y)).eq_or_lt.resolve_right
        (h.2 (WithBot.bot_lt_coe x))).symm
  rintro rfl
  refine ⟨WithBot.bot_lt_coe _,fun z hz h ↦ ?_⟩
  induction z using WithBot.recBotCoe with
  | bot => exact lt_irrefl _ hz
  | coe z => exact h.not_ge (WithBot.coe_le_coe.mpr (hx z))

theorem withBot_edges {A : Type*} [PartialOrder A] [Finite (WithBot A)]
    {x : A} (hx : ∀ a, x ≤ a) : coverCount (WithBot A) = coverCount A + 1 := by
  have he : Set.range (WithBot.some : A → WithBot A) = {a | a ≠ ⊥} := by
    rw [WithBot.range_coe]
    ext a
    rw [Set.mem_Ioi,Set.mem_setOf_eq,bot_lt_iff_ne_bot]
  have hc := Collision.count_delete_bottom (fun _ ↦ bot_le) (withBot_edge hx)
  rw [← he,Collision.count_inside _ WithBot.coe_injective (fun _ _ ↦ WithBot.coe_covBy_coe)] at hc
  exact hc.symm

theorem withBot_no_edges {A : Type*} [PartialOrder A] [IsEmpty A] :
    coverCount (WithBot A) = 0 := by
  have he (y : WithBot A) : y = ⊥ := by
    induction y using WithBot.recBotCoe with
    | bot => rfl
    | coe a => exact isEmptyElim a
  haveI : IsEmpty (Edges (WithBot A)) := ⟨fun e ↦ e.property.ne
    ((he _).trans (he _).symm)⟩
  exact Nat.card_of_isEmpty

end FiniteHilbert.Segre.Kronecker
