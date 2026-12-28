import FiniteHilbert.MergedOrder
import FiniteHilbert.AllowedLimit

/-! Changing the assignment off the recorded labels does not change the merge. -/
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

theorem joined_congr (he : L.Perm rows.flatten) {g : ℂ → ℂ}
    (hf : ∀ z ∈ L, f z.1 = g z.1) : joined rows f = joined rows g := by
  apply congrArg List.flatten
  apply List.map_congr_left
  intro R hr
  apply congrArg pack
  apply List.map_congr_left
  intro z hz
  exact Prod.ext (hf z (he.mem_iff.mpr (List.mem_flatten.mpr ⟨R,hr,hz⟩))) rfl

theorem Positions.joined (hi : Positions L u ι) (he : L.Perm rows.flatten)
    (f : ℂ → ℂ) : Collision.joined rows ((f ∘ u) ∘ ι) = Collision.joined rows f :=
  joined_congr he (fun z hz ↦ congrArg f (hi z hz))

theorem admissible_size (h : Admissible L) : 2 ≤ size L := by
  by_contra! ht
  cases L with
  | nil => exact (Nat.not_lt_zero _) (h.2 0)
  | cons z L =>
    obtain ⟨a,m⟩ := z
    obtain ⟨hm,_⟩ := (valid_cons ..).mp h.1
    have ha := h.2 a
    rw [profile_cons,if_pos rfl] at ha
    omega

end FiniteHilbert.Segre.Collision
