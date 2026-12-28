import Mathlib.Logic.Equiv.Set

/-! Two descriptions of a quotient by equality of labels. -/
namespace FiniteHilbert

theorem common_fibres {A B C : Type*} {s : Set A} {t : Set B} {f : A → B} {g : A → C}
    (ht : t = f '' s) (he : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    ∃ e : t ≃ (g '' s), ∀ b, ∃ x ∈ s, f x = b.val ∧ g x = (e b).val := by
  have hs (b : t) : ∃ x ∈ s, f x = b.val := ht.le b.property
  choose r hr hf using hs
  let h (b : t) : g '' s := ⟨_,r b,hr b,rfl⟩
  have hh : Function.Bijective h := by
    constructor
    · intro a b hab
      apply Subtype.ext
      rw [← hf a,← hf b]
      exact (he _ (hr a) _ (hr b)).mpr (congrArg Subtype.val hab)
    rintro ⟨_,x,hx,rfl⟩
    let b : t := ⟨_,ht.ge ⟨x,hx,rfl⟩⟩
    exact ⟨b,Subtype.ext ((he _ (hr b) _ hx).mp (hf b))⟩
  exact ⟨Equiv.ofBijective h hh,fun b ↦ ⟨r b,hr b,hf b,rfl⟩⟩

end FiniteHilbert
