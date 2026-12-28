import FiniteHilbert.OrderCounts
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod

/-!
# Joining two consecutive layers

Each vertex x of the first layer has one edge to f(x) in the second.
Strict monotonicity makes every such edge a cover, even if two incomparable
vertices have the same image. The layers themselves may be arbitrary posets.
-/

namespace FiniteHilbert

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

structure Link (P Q : Type) [PartialOrder P] [PartialOrder Q] where
  send : P → Q
  strict : StrictMono send

inductive Glue (f : Link P Q)
  | upper : P → Glue f
  | lower : Q → Glue f

namespace Glue

variable {f : Link P Q} {x y : P} {u v : Q}

def asSum (f : Link P Q) : Glue f ≃ P ⊕ Q where
  toFun
    | upper x => .inl x
    | lower u => .inr u
  invFun
    | .inl x => upper x
    | .inr u => lower u
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

instance (f : Link P Q) [Finite P] [Finite Q] : Finite (Glue f) :=
  Finite.of_equiv _ (asSum f).symm

theorem vertices (f : Link P Q) [Finite P] [Finite Q] :
    Nat.card (Glue f) = Nat.card P + Nat.card Q :=
  (Nat.card_congr (asSum f)).trans Nat.card_sum

def below : Glue f → Glue f → Prop
  | upper x, upper y => x ≤ y
  | lower u, lower v => u ≤ v
  | lower u, upper x => u ≤ f.send x
  | upper _, lower _ => False

instance : PartialOrder (Glue f) where
  le := below
  le_refl a := by cases a <;> exact le_rfl
  le_trans := by
    rintro (_|_) (_|_) (_|_) h k <;> simp only [below] at * <;> try contradiction
    · exact h.trans k
    · exact h.trans (f.strict.monotone k)
    · exact h.trans k
    · exact h.trans k
  le_antisymm := by
    rintro (_|_) (_|_) h k <;> simp only [below] at * <;> try contradiction
    · exact congrArg upper (le_antisymm h k)
    · exact congrArg lower (le_antisymm h k)

@[simp] theorem upper_le : (upper x : Glue f) ≤ upper y ↔ x ≤ y := Iff.rfl

@[simp] theorem lower_le : (lower u : Glue f) ≤ lower v ↔ u ≤ v := Iff.rfl

@[simp] theorem cross_le : (lower u : Glue f) ≤ upper x ↔ u ≤ f.send x := Iff.rfl

@[simp] theorem not_back : ¬ (upper x : Glue f) ≤ lower u := id

@[simp] theorem upper_lt : (upper x : Glue f) < upper y ↔ x < y := by
  simp only [lt_iff_le_not_ge, upper_le]

@[simp] theorem lower_lt : (lower u : Glue f) < lower v ↔ u < v := by
  simp only [lt_iff_le_not_ge, lower_le]

@[simp] theorem cross_lt : (lower u : Glue f) < upper x ↔ u ≤ f.send x := by
  simp only [lt_iff_le_not_ge, cross_le, not_back, not_false_eq_true, and_true]

theorem upper_cov : (upper x : Glue f) ⋖ upper y ↔ x ⋖ y := by
  constructor
  · intro h
    exact ⟨upper_lt.mp h.lt, fun z hz hz' ↦ h.2 (upper_lt.mpr hz) (upper_lt.mpr hz')⟩
  intro h
  refine ⟨upper_lt.mpr h.lt, ?_⟩
  rintro (z|w) hz hz'
  · exact h.2 (upper_lt.mp hz) (upper_lt.mp hz')
  · exact not_back hz.le

theorem lower_cov : (lower u : Glue f) ⋖ lower v ↔ u ⋖ v := by
  constructor
  · intro h
    exact ⟨lower_lt.mp h.lt, fun z hz hz' ↦ h.2 (lower_lt.mpr hz) (lower_lt.mpr hz')⟩
  intro h
  refine ⟨lower_lt.mpr h.lt, ?_⟩
  rintro (z|w) hz hz'
  · exact not_back hz'.le
  · exact h.2 (lower_lt.mp hz) (lower_lt.mp hz')

theorem cross_cov : (lower u : Glue f) ⋖ upper x ↔ u = f.send x := by
  constructor
  · intro h
    exact (cross_lt.mp h.lt).eq_or_lt.resolve_right fun he ↦
      h.2 (lower_lt.mpr he) (cross_lt.mpr le_rfl)
  rintro rfl
  refine ⟨cross_lt.mpr le_rfl, ?_⟩
  rintro (y|v) h k
  · exact (f.strict (upper_lt.mp k)).not_ge (cross_lt.mp h)
  · exact (lower_lt.mp h).not_ge (cross_lt.mp k)

def partition (f : Link P Q) : Edges (Glue f) ≃ (Edges P ⊕ Edges Q) ⊕ P where
  toFun
    | ⟨(upper x, upper y), h⟩ => .inl (.inl ⟨(x, y), upper_cov.mp h⟩)
    | ⟨(lower u, lower v), h⟩ => .inl (.inr ⟨(u, v), lower_cov.mp h⟩)
    | ⟨(upper x, lower _), _⟩ => .inr x
    | ⟨(lower _, upper _), h⟩ => (not_back h.le).elim
  invFun
    | .inl (.inl ⟨(x, y), h⟩) => ⟨(upper x, upper y), upper_cov.mpr h⟩
    | .inl (.inr ⟨(u, v), h⟩) => ⟨(lower u, lower v), lower_cov.mpr h⟩
    | .inr x => ⟨(upper x, lower (f.send x)), cross_cov.mpr rfl⟩
  left_inv := by
    rintro ⟨⟨x|u, y|v⟩, h⟩
    · rfl
    · have he := cross_cov.mp h
      subst v
      rfl
    · exact (not_back h.le).elim
    · rfl
  right_inv := by rintro ((_|_)|_) <;> rfl

theorem covers (f : Link P Q) [Finite P] [Finite Q] :
    coverCount (Glue f) = coverCount P + coverCount Q + Nat.card P := by
  unfold coverCount
  rw [Nat.card_congr (partition f), Nat.card_sum, Nat.card_sum]

theorem bottom (f : Link P Q) (u : Q) (h : ∀ v, u ≤ v) : ∀ a : Glue f, lower u ≤ a := by
  rintro (x|v) <;> exact h _

theorem top (f : Link P Q) (x : P) (hx : ∀ y, y ≤ x) (h : ∀ v, v ≤ f.send x) :
    ∀ a : Glue f, a ≤ upper x := by
  rintro (y|v)
  · exact hx _
  · exact h _

end Glue

end FiniteHilbert
