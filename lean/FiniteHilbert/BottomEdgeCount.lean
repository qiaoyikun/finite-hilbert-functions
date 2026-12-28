import FiniteHilbert.DirectedCovers

/-! Deleting a bottom element with just one upper cover removes one arrow. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {A B : Type*} [PartialOrder A] [PartialOrder B]
  {S T U : Set A} {x y z : A}

theorem inside_univ (A : Type*) [PartialOrder A] : inside (Set.univ : Set A) = Nat.card (Edges A) := by
  have he : Set.range (id : A → A) = Set.univ := Set.range_id
  rw [← he,count_inside _ Function.injective_id (fun _ _ ↦ Iff.rfl)]

theorem count_delete_bottom [Finite A] (hx : ∀ a, x ≤ a) (hy : ∀ a, x ⋖ a ↔ a = y) :
    inside {a | a ≠ x} + 1 = Nat.card (Edges A) := by
  let S := {a | a ≠ x}
  have h : arrows Set.univ Set.univ = insert (y,x) (arrows S S) := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨_,_,(ha : b ⋖ a)⟩
      by_cases hb : b = x
      · subst b
        exact .inl (Prod.ext ((hy _).mp ha) rfl)
      exact .inr ⟨fun (he : a = x) ↦ ha.lt.not_ge (he.le.trans (hx b)),hb,ha⟩
    rintro (he|he)
    · cases he
      exact ⟨Set.mem_univ _,Set.mem_univ _,(hy _).mpr rfl⟩
    exact ⟨Set.mem_univ _,Set.mem_univ _,he.2.2⟩
  have hn : (y,x) ∉ arrows S S := fun e ↦ e.2.1 rfl
  rw [← inside_univ A,inside,inside,h,Set.ncard_insert_of_notMem hn]

end FiniteHilbert.Segre.Collision
