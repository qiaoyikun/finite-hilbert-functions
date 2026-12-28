import FiniteHilbert.CollisionSpecialization
import FiniteHilbert.DominanceSpecialization

/-! Factor the order through the merged regular class before applying transfers. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
open SymSq.Minors
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}
open Deformation

theorem Ranked.factor (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hx : Represents L x) (hy : Represents M y) (hi : Positions L u ι)
    (hw : BinaryForms.Limit (BinaryForms.images u) w)
    (hd : Dominates (joined rows (w ∘ ι)) M) :
    ∃ z, Represents (joined rows (w ∘ ι)) z ∧ y ≤ z ∧ z ≤ x := by
  have hm := (admissible_iff (represented_size hy)).mpr ⟨y,hy⟩
  have hs : size (joined rows (w ∘ ι)) = n := by
    rw [hr.joined_size]
    exact (he.symm.map Prod.snd).sum_eq.trans (represented_size hx)
  have ha : Admissible (joined rows (w ∘ ι)) := by
    refine ⟨hr.joined_valid _,fun a ↦ ?_⟩
    rw [hs.trans (represented_size hy).symm]
    exact (hd a 1).trans_lt (hm.2 a)
  obtain ⟨z,hz⟩ := (admissible_iff hs).mp ha
  exact ⟨z,hz,dominance_le hz hy hd,hr.merged_le he hx hi hw hz⟩

theorem Ranked.specialize (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hx : Represents L x) (hy : Represents M y) (hi : Positions L u ι)
    (hw : BinaryForms.Limit (BinaryForms.images u) w)
    (hd : Dominates (joined rows (w ∘ ι)) M) : y ≤ x := by
  obtain ⟨_,_,h₁,h₂⟩ := hr.factor he hx hy hi hw hd
  exact h₁.trans h₂

end FiniteHilbert.Segre.Collision
