import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.CardEmbedding

/-! The number of ordered selections with a prescribed list of labels. -/
noncomputable section
namespace FiniteHilbert
open scoped Classical

variable {ι M A : Type*} {B : M → Finset A} {w : ι → M}

def selections (B : M → Finset A) (w : ι → M) : Set (ι → A) :=
  {x | Function.Injective x ∧ ∀ i, x i ∈ B (w i)}

def selectionEquiv (hd : ∀ {z m n}, z ∈ B m → z ∈ B n → m = n) (w : ι → M) :
    selections B w ≃ (∀ m, {i // w i = m} ↪ ↥(B m)) where
  toFun x m :=
    ⟨fun i ↦ ⟨x.val i.val, by simpa only [i.property] using x.property.2 i.val⟩,
      fun _ _ h ↦ Subtype.ext (x.property.1 (congrArg Subtype.val h))⟩
  invFun f := ⟨fun i ↦ (f (w i) ⟨i,rfl⟩).val, by
    refine ⟨?_,fun i ↦ (f (w i) ⟨i,rfl⟩).property⟩
    intro i j h
    dsimp only at h
    have e : w i = w j := hd (f (w i) ⟨i,rfl⟩).property
      (by rw [h]; exact (f (w j) ⟨j,rfl⟩).property)
    have aux (m) (p : w i = m) :
        (f m ⟨i,p⟩).val = (f (w i) ⟨i,rfl⟩).val := by subst m; rfl
    have H := (aux (w j) e).trans h
    exact congrArg Subtype.val ((f _).injective (Subtype.ext H))⟩
  left_inv _ := rfl
  right_inv f := by
    funext m
    ext ⟨i,hi⟩
    subst m
    rfl

variable [Fintype M]

theorem selections_finite (hd : ∀ {z m n}, z ∈ B m → z ∈ B n → m = n) (w : ι → M) :
    (selections B w).Finite := by
  let e := selectionEquiv hd w
  exact Set.finite_coe_iff.mp (Finite.of_injective e e.injective)

theorem selections_card [Finite ι] (hd : ∀ {z m n}, z ∈ B m → z ∈ B n → m = n) (w : ι → M) :
    (selections B w).ncard = ∏ m, (B m).card.descFactorial (Nat.card {i // w i = m}) := by
  letI := Fintype.ofFinite ι
  rw [← Set.Nat.card_coe_set_eq,Nat.card_congr (selectionEquiv hd w),
    Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_embedding_eq,Fintype.card_coe,Nat.card_eq_fintype_card]

end FiniteHilbert
