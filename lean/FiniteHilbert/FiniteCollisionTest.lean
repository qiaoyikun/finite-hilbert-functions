import FiniteHilbert.CollisionSupport

/-! A finite comparison of ordered tuples by equality, cross-ratios and upper-half orders. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}
open Deformation
open SymSq.Minors
open scoped ENat

def TupleTest (u v : Vec n) : Prop :=
  BinaryForms.Test u v ∨
    ∃ j k, ∀ i, v i = if u i = u j then v j else v k

theorem tuple_iff (hn : 0 < n) :
    TupleTest u v ↔ BinaryForms.Limit (BinaryForms.images u) v := by
  rw [TupleTest,BinaryForms.ordered_limit_iff,BinaryForms.test_iff]
  apply or_congr_right
  constructor
  · rintro ⟨j,k,h⟩
    by_cases he : v j = v k
    · left
      have hc (i) : v i = v k := by simpa [he] using h i
      exact fun i l ↦ (hc i).trans (hc l).symm
    exact .inr ⟨j,v k,he,h⟩
  rintro (hc | ⟨j,c,_,he⟩)
  · exact ⟨⟨0,hn⟩,⟨0,hn⟩,fun i ↦ by rw [ite_self,hc i ⟨0,hn⟩]⟩
  by_cases h : ∃ k, u k ≠ u j
  · obtain ⟨k,hk⟩ := h
    have hc : v k = c := (he k).trans (if_neg hk)
    exact ⟨j,k,fun i ↦ by rw [hc]; exact he i⟩
  push_neg at h
  exact ⟨j,j,fun i ↦ (he i).trans (by rw [if_pos (h i),ite_self])⟩

theorem finite_iff (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M)
    (hu : Roots L u) (hi : Positions L u ι) (hv : Roots M v) :
    y ≤ x ↔ ∃ σ : Perm (Fin n), TupleTest u (v ∘ σ) ∧
      UpperBounds A B L ((v ∘ σ) ∘ ι) := by
  have hx : Represents L x := ⟨A,h,ha,hl⟩
  have ha' := (admissible_iff (represented_size hx)).mpr ⟨x,hx⟩
  have hn : 2 ≤ n := (admissible_size ha').trans (represented_size hx).le
  rw [le_iff hn ha hb h g hl hm hu hi hv]
  exact exists_congr fun _ ↦ and_congr (tuple_iff (by omega)).symm
    (upper_bounds_iff h g hl hm).symm

theorem polar_finite_iff {q : ℕ} {x' y' : Classes [1,n,q]}
    (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M)
    (hu : Roots L u) (hi : Positions L u ι) (hv : Roots M v)
    (px : DualPair x x') (py : DualPair y y') :
    y' ≤ x' ↔ ∃ σ : Perm (Fin n), TupleTest u (v ∘ σ) ∧
      UpperBounds A B L ((v ∘ σ) ∘ ι) :=
  (SymSq.Fixed.polar_le_iff px py).trans (finite_iff ha hb h g hl hm hu hi hv)

end FiniteHilbert.Segre.Collision
