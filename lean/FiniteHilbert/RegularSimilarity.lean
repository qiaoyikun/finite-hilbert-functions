import FiniteHilbert.RegularTransport
import FiniteHilbert.SimultaneousCongruence

/-! Simultaneous similarity for a prescribed change of outputs. -/
open Module
namespace FiniteHilbert.Congruence

variable {K U V W Z : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
  {B : U →ₗ[K] U →ₗ[K] W} {C : V →ₗ[K] V →ₗ[K] Z} {b : Dual K Z}

theorem simultaneous (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x)
    (w : W ≃ₗ[K] Z) (k : Regular C b) :
    (∃ g : U ≃ₗ[K] V, Transports w g g B C) ↔
    ∃ (h : Regular B (w.dualMap b)) (u : U ≃ₗ[K] V), Intertwines h k u := by
  constructor
  · rintro ⟨g,ht⟩
    exact ⟨ht.regular k,g,ht.similar k⟩
  rintro ⟨h,u,hi⟩
  have ht := hi.transports hs hs'
  obtain ⟨g,hg⟩ := symmetrize C hs' u (partner h k u)
    (fun x y ↦ by rw [← ht,← ht,hs])
  exact ⟨g,fun x y ↦ (ht x y).trans (hg x y)⟩

end FiniteHilbert.Congruence
