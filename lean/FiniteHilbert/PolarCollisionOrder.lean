import FiniteHilbert.RegularRecordOrder
import FiniteHilbert.FixedLimitClasses

/-! The minor and partition tests for regular pencils and their polar algebras. -/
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

theorem minor_iff (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M) :
    y ≤ x ↔ ∃ f, Allowed L f ∧ Bounds A B L f := by
  obtain ⟨rows,hr,he⟩ := ranked_exists hl.pos
  rw [hr.regular_iff he ⟨A,h,ha,hl⟩ ⟨B,g,hb,hm⟩]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ (hr.bounds_iff he h g hl hm f).symm

variable {q : ℕ} {x' y' : Classes [1,n,q]}

theorem Ranked.polar_iff (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hx : Represents L x) (hy : Represents M y) (px : DualPair x x') (py : DualPair y y') :
    y' ≤ x' ↔ ∃ f, Allowed L f ∧ Dominates (joined rows f) M :=
  (SymSq.Fixed.polar_le_iff px py).trans (hr.regular_iff he hx hy)

theorem polar_minor_iff (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M) (px : DualPair x x') (py : DualPair y y') :
    y' ≤ x' ↔ ∃ f, Allowed L f ∧ Bounds A B L f :=
  (SymSq.Fixed.polar_le_iff px py).trans (minor_iff ha hb h g hl hm)

end FiniteHilbert.Segre.Collision
