import FiniteHilbert.DirectedCovers

/-! An arrow on unordered pairs determines the stationary entry and the changing cover. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {A B : Type*} [PartialOrder A] [PartialOrder B]
  {S T U : Set A} {x y z : A}
variable {g : A → A → B}
  (he : ∀ a b c d, g a b = g c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c))
  (hc : ∀ a b c d, g c d ⋖ g a b ↔ (c,d) ⋖ (a,b) ∨ (d,c) ⋖ (a,b))

omit [PartialOrder B] in
include he in
theorem exchange_injective :
    Function.Injective (fun e : Edges A × A ↦ (g e.1.val.1 e.2,g e.1.val.2 e.2)) := by
  rintro ⟨⟨⟨a,b⟩,h⟩,w⟩ ⟨⟨⟨c,d⟩,k⟩,z⟩ p
  change b ⋖ a at h
  change d ⋖ c at k
  change (g a w,g b w) = (g c z,g d z) at p
  have h₁ := (he a w c z).mp (congrArg Prod.fst p)
  have h₂ := (he b w d z).mp (congrArg Prod.snd p)
  have hw : w = z := by
    rcases h₁ with hx|hx
    · exact hx.2
    rcases h₂ with hy|hy
    · exact hy.2
    exact (h.ne (hy.1.trans hx.1.symm)).elim
  subst z
  have ha : a = c := h₁.elim And.left fun q ↦ q.1.trans q.2
  have hb : b = d := h₂.elim And.left fun q ↦ q.1.trans q.2
  exact Prod.ext (Subtype.ext (Prod.ext ha hb)) rfl

include he hc in
theorem exchange_count :
    inside (Set.range (Function.uncurry g)) = Nat.card (Edges A) * Nat.card A := by
  let R := Set.range (Function.uncurry g)
  let f : Edges A × A → ↥(arrows R R) :=
    fun e ↦ ⟨(g e.1.val.1 e.2,g e.1.val.2 e.2),⟨(_,e.2),rfl⟩,⟨(_,e.2),rfl⟩,
      (hc _ _ _ _).mpr (.inl (Prod.covBy_iff.mpr (.inl ⟨e.1.property,rfl⟩)))⟩
  have hg (x y : A) : g x y = g y x := (he _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)
  have hb : Function.Bijective f := by
    refine ⟨fun p q h ↦ exchange_injective he (congrArg Subtype.val h),?_⟩
    rintro ⟨⟨x,y⟩,⟨⟨a,b⟩,hx⟩,⟨⟨c,d⟩,hy⟩,h⟩
    change g a b = x at hx
    change g c d = y at hy
    subst x y
    rcases (hc a b c d).mp h with h|h
    · rcases Prod.covBy_iff.mp h with ⟨hu,(e : d = b)⟩|⟨hu,(e : c = a)⟩
      · subst d; exact ⟨(⟨(a,c),hu⟩,b),rfl⟩
      subst c
      exact ⟨(⟨(b,d),hu⟩,a),Subtype.ext (Prod.ext (hg _ _) (hg _ _))⟩
    rcases Prod.covBy_iff.mp h with ⟨hu,(e : c = b)⟩|⟨hu,(e : d = a)⟩
    · subst c
      exact ⟨(⟨(a,d),hu⟩,b),Subtype.ext (Prod.ext rfl (hg _ _))⟩
    subst d
    exact ⟨(⟨(b,c),hu⟩,a),Subtype.ext (Prod.ext (hg _ _) rfl)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hb).symm).trans (Nat.card_prod _ _)

end FiniteHilbert.Segre.Collision
