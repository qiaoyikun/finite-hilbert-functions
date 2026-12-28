import FiniteHilbert.AllowedCollision
import FiniteHilbert.TrackedMatch

/-! Extracting one allowed map from an ordered projective limit. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}

theorem Positions.allowed (hi : Positions L u ι) (hn : 0 < n)
    (hw : BinaryForms.Limit (BinaryForms.images u) w) :
    ∃ f, Allowed L f ∧ w = f ∘ u := by
  rcases ordered_limit hw with hv | hc | ⟨j,c,_,he⟩
  · obtain ⟨a,b,c,d,hd,hp,he⟩ := hi.assignment hv
    exact ⟨_,.inl ⟨a,b,c,d,hd,hp,rfl⟩,he⟩
  · let c := w ⟨0,hn⟩
    refine ⟨_,.inr ⟨0,c,c,rfl⟩,?_⟩
    funext i
    simpa [BinaryForms.exception] using hc i ⟨0,hn⟩
  exact ⟨_,.inr ⟨u j,w j,c,rfl⟩,funext he⟩

end FiniteHilbert.Segre.Collision
