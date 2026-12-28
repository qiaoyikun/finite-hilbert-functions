import FiniteHilbert.OrderCounts
import Mathlib.Data.Set.Card
import Mathlib.Data.Finite.Prod

/-! A directed edge is counted as an ordered pair of actual elements. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {A B : Type*} [PartialOrder A] [PartialOrder B]
  {S T U : Set A} {x y z : A}

def arrows (S T : Set A) : Set (A × A) :=
  {e | e.1 ∈ S ∧ e.2 ∈ T ∧ e.2 ⋖ e.1}

def inside (S : Set A) := (arrows S S).ncard

theorem finite_arrows (hs : S.Finite) (ht : T.Finite) : (arrows S T).Finite :=
  (hs.prod ht).subset fun _ he ↦ ⟨he.1,he.2.1⟩

theorem count_inside (g : A → B) (hi : Function.Injective g)
    (hc : ∀ x y, g y ⋖ g x ↔ y ⋖ x) :
    inside (Set.range g) = Nat.card (Edges A) := by
  let f : Edges A → ↥(arrows (Set.range g) (Set.range g)) :=
    fun e ↦ ⟨(g e.val.1,g e.val.2),⟨_,rfl⟩,⟨_,rfl⟩,(hc _ _).mpr e.property⟩
  have hb : Function.Bijective f := by
    constructor
    · intro e d h
      exact Subtype.ext (Prod.ext (hi (congrArg (fun z ↦ z.val.1) h))
        (hi (congrArg (fun z ↦ z.val.2) h)))
    rintro ⟨⟨x,y⟩,⟨p,hp⟩,⟨q,hq⟩,h⟩
    change g p = x at hp
    change g q = y at hq
    subst x y
    exact ⟨⟨(p,q),(hc p q).mp h⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hb).symm

end FiniteHilbert.Segre.Collision
