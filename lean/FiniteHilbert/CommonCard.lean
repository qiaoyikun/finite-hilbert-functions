import FiniteHilbert.CommonFibres
import Mathlib.Data.Set.Card

/-! Two labellings with the same fibres give the same count on any finite subset. -/
namespace FiniteHilbert

theorem common_card {A B C : Type*} [DecidableEq B] [DecidableEq C]
    {f : A → B} {g : A → C} (h : ∀ i j, f i = f j ↔ g i = g j) (S : Finset A) :
    (S.image f).card = (S.image g).card := by
  obtain ⟨e,_⟩ := common_fibres (s := (S : Set A)) (f := f) (g := g) rfl
    (fun i _ j _ ↦ h i j)
  have he : ((S.image f : Finset B) : Set B).ncard = ((S.image g : Finset C) : Set C).ncard := by
    rw [Finset.coe_image,Finset.coe_image]
    exact Nat.card_congr e
  simpa [-Finset.coe_image] using he

end FiniteHilbert
