import FiniteHilbert.OrderSymmetry
import FiniteHilbert.Glue

/-!
# Recognizing the lower layers in an order sum with matching covers

If the top of the lower part is fixed, that part is preserved. Once
it is fixed pointwise, the vertical covers distinguish the upper part.
-/

noncomputable section
namespace FiniteHilbert.Symmetry
open Glue

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

theorem fixed_top {x : P} (hx : IsTop x) (e : P ≃o P) : e x = x :=
  le_antisymm (hx _) (by simpa using e.monotone (hx (e.symm x)))

theorem glue_rigid [Finite Q] {f : Link P Q} {q : Q} (hq : IsTop q)
    (hf : Function.Injective f.send) (hr : Rigid Q)
    (he : ∀ e : Glue f ≃o Glue f, e (lower q) = lower q) : Rigid (Glue f) := by
  intro e
  have hh : ∀ x : Q, ∃ y : Q, e (lower x) = lower y := by
    intro x
    have h := e.monotone ((lower_le (f := f)).mpr (hq x))
    rw [he] at h
    cases h' : e (lower x) with
    | upper u => rw [h'] at h; exact (not_back h).elim
    | lower y => exact ⟨y,rfl⟩
  choose g hg using hh
  have hi : Function.Injective g := by
    intro x y h
    exact lower.inj (e.injective (by rw [hg,hg,h]))
  let r : Q ≃o Q :=
    { toEquiv := Equiv.ofBijective g ⟨hi,Finite.injective_iff_surjective.mp hi⟩
      map_rel_iff' := by
        intro x y
        change g x ≤ g y ↔ x ≤ y
        rw [← lower_le (f := f),← hg,← hg,e.le_iff_le,lower_le] }
  have fixed : ∀ x, e (lower x) = lower x := by
    intro x
    exact (hg x).trans (congrArg lower (hr r x))
  rintro (x|u)
  · have hc := e.map_covBy.mpr ((cross_cov (f := f) (u := f.send x) (x := x)).mpr rfl)
    rw [fixed] at hc
    cases ha : e (upper x) with
    | upper y =>
      rw [ha] at hc
      exact congrArg upper (hf (cross_cov.mp hc).symm)
    | lower y =>
      have hb := e.injective (ha.trans (fixed y).symm)
      contradiction
  exact fixed u

/-- A local property preserved by any order isomorphism. -/
def TwoOrFewer (x : P) : Prop := ∃ a b, ∀ u, u ⋖ x → u = a ∨ u = b

theorem TwoOrFewer.map {x : P} (h : TwoOrFewer x) (e : P ≃o Q) : TwoOrFewer (e x) := by
  obtain ⟨a,b,ha⟩ := h
  refine ⟨e a,e b,?_⟩
  intro v hv
  obtain ⟨u,rfl⟩ := e.surjective v
  exact (ha u (e.map_covBy.mp hv)).imp (congrArg e) (congrArg e)

theorem TwoOrFewer.lower {x : Q} (h : TwoOrFewer x) (f : Link P Q) :
    TwoOrFewer (Glue.lower x : Glue f) := by
  obtain ⟨a,b,ha⟩ := h
  refine ⟨Glue.lower a,Glue.lower b,?_⟩
  rintro (u|v) hv
  · exact (not_back hv.le).elim
  exact (ha v (lower_cov.mp hv)).imp (congrArg Glue.lower) (congrArg Glue.lower)

theorem three_children {a b c x : P} (ha : a ⋖ x) (hb : b ⋖ x) (hc : c ⋖ x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ TwoOrFewer x := by
  rintro ⟨u,v,h⟩
  rcases h a ha with rfl|rfl <;> rcases h b hb with rfl|rfl <;>
    rcases h c hc with rfl|rfl <;> contradiction

theorem two_top (f : Link P Q) {x y : P} (h : ∀ u, u ⋖ x → u = y) :
    TwoOrFewer (upper x : Glue f) := by
  refine ⟨upper y,lower (f.send x),?_⟩
  rintro (u|v) hv
  · exact .inl (congrArg upper (h _ (upper_cov.mp hv)))
  exact .inr (congrArg lower (cross_cov.mp hv))

theorem fixed_lower [Finite Q] {x y : P} {f : Link P Q}
    (hx : IsTop x) (hy : ∀ u, u ⋖ x → u = y)
    (hb : ¬ TwoOrFewer (upper y : Glue f)) (hs : TwoOrFewer (f.send x))
    (hq : IsTop (f.send x)) (hf : Function.Injective f.send) (hr : Rigid Q) :
    Rigid (Glue f) := by
  apply glue_rigid hq hf hr
  intro e
  have h : (lower (f.send x) : Glue f) ⋖ upper x := cross_cov.mpr rfl
  have he := e.map_covBy.mpr h
  rw [fixed_top (Glue.top f x hx hq) e] at he
  cases hu : e (lower (f.send x)) with
  | lower q =>
    rw [hu] at he
    exact congrArg lower (cross_cov.mp he)
  | upper p =>
    rw [hu] at he
    have hp := (hs.lower f).map e
    rw [hu,hy _ (upper_cov.mp he)] at hp
    exact (hb hp).elim

end FiniteHilbert.Symmetry
