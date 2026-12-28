import FiniteHilbert.DirectedCovers

/-! Count internal and crossing arrows by their endpoints. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {A B : Type*} [PartialOrder A] [PartialOrder B]
  {S T U : Set A} {x y z : A}

theorem across_count (h : ∀ x ∈ S, ∃! y, y ∈ T ∧ y ⋖ x) :
    (arrows S T).ncard = S.ncard := by
  apply Set.ncard_congr (fun e _ ↦ e.1) (fun e he ↦ he.1)
  · rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨hx,hy⟩ ⟨_,hy'⟩ (he : x = x')
    subst x'
    exact Prod.ext rfl ((h x hx).unique hy hy')
  intro x hx
  obtain ⟨y,hy,_⟩ := h x hx
  exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem layer_count (ht : T.Finite) (hs : S.Finite) (hd : Disjoint T S)
    (hn : ∀ x ∈ T, ∀ y ∈ S, ¬ y ⋖ x) (h : ∀ x ∈ S, ∃! y, y ∈ T ∧ y ⋖ x) :
    inside (T ∪ S) = inside T + inside S + S.ncard := by
  have he : arrows (T ∪ S) (T ∪ S) = arrows T T ∪ arrows S S ∪ arrows S T := by
    ext e
    constructor
    · rintro ⟨hx,hy,g⟩
      rcases hx with a|a <;> rcases hy with b|b
      · exact .inl (.inl ⟨a,b,g⟩)
      · exact (hn _ a _ b g).elim
      · exact .inr ⟨a,b,g⟩
      exact .inl (.inr ⟨a,b,g⟩)
    rintro ((⟨a,b,g⟩|⟨a,b,g⟩)|⟨a,b,g⟩)
    · exact ⟨.inl a,.inl b,g⟩
    · exact ⟨.inr a,.inr b,g⟩
    exact ⟨.inr a,.inl b,g⟩
  have h₁ : Disjoint (arrows T T) (arrows S S) :=
    Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp hd a.1 b.1
  have h₂ : Disjoint (arrows T T ∪ arrows S S) (arrows S T) := by
    rw [Set.disjoint_left]
    rintro _ (a|a) b
    · exact Set.disjoint_left.mp hd a.1 b.1
    exact Set.disjoint_left.mp hd b.2.1 a.2.1
  rw [inside,he,Set.ncard_union_eq h₂ ((finite_arrows ht ht).union (finite_arrows hs hs))
    (finite_arrows hs ht),Set.ncard_union_eq h₁ (finite_arrows ht ht) (finite_arrows hs hs),
    across_count h]
  rfl

end FiniteHilbert.Segre.Collision
