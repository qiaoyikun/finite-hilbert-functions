import FiniteHilbert.RegularNeighbors
import FiniteHilbert.FiniteRegularLower

/-! Descend a parametrization to a certified adjacency list of regular algebra classes. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}

structure KeyModel (x : Classes [1,n,2]) (ks : List RegKey) where
  code : regularBelow x → RegKey
  inj : Function.Injective code
  distinct : ks.Nodup
  keys : ∀ z, z ∈ ks ↔ ∃ a, z = code a
  lower : ∀ a z, z ∈ lowerKeys n (code a) ↔ ∃ b, b.val ⋖ a.val ∧ z = code b

theorem descendKeys {V : Type*} (f : V → Classes [1,n,2]) (g : V → RegKey)
    (nodes : ∀ y, y ∈ regularBelow x ↔ ∃ a, y = f a)
    (eq : ∀ a b, g a = g b ↔ f a = f b) (nd : ks.Nodup)
    (keys : ∀ z, z ∈ ks ↔ ∃ a, z = g a)
    (lower : ∀ a z, z ∈ lowerKeys n (g a) ↔ ∃ b, f b ⋖ f a ∧ z = g b) :
    ∃ D : KeyModel x ks, ∀ a b, b.val = f a → D.code b = g a := by
  choose s hs using fun b : regularBelow x ↦ (nodes _).mp b.property
  have hk (a : V) (b : regularBelow x) (e : b.val = f a) : g (s b) = g a :=
    (eq _ _).mpr ((hs b).symm.trans e)
  refine ⟨⟨g ∘ s,?_,nd,?_,?_⟩,hk⟩
  · intro a b h
    exact Subtype.ext ((hs a).trans (((eq _ _).mp h).trans (hs b).symm))
  · intro z
    rw [keys]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨⟨f a,(nodes _).mpr ⟨a,rfl⟩⟩,(hk _ _ rfl).symm⟩
    rintro ⟨b,rfl⟩
    exact ⟨s b,rfl⟩
  intro a z
  rw [Function.comp_apply,lower]
  constructor
  · rintro ⟨b,h,rfl⟩
    exact ⟨⟨f b,(nodes _).mpr ⟨b,rfl⟩⟩,(hs a).symm ▸ h,(hk _ _ rfl).symm⟩
  rintro ⟨b,h,rfl⟩
  exact ⟨s b,by rwa [← hs a,← hs b],rfl⟩

end FiniteHilbert.Segre.Collision
