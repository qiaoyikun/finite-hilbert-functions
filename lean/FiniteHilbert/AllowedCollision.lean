import FiniteHilbert.OrderedRootClosure
import FiniteHilbert.TrackedRoots

/-! Two types of maps of a labelled support, allowing a constant as a special case. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}

def Allowed (L : Blocks ℂ) (f : ℂ → ℂ) : Prop :=
  (∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧ Avoids L a b ∧ f = Segre.move a b c d) ∨
    ∃ a b c : ℂ, f = BinaryForms.exception a b c

theorem Allowed.limit (h : Allowed L f) (hu : Roots L u) :
    BinaryForms.Limit (BinaryForms.images u) (f ∘ u) := by
  rcases h with ⟨a,b,c,d,hd,hp,rfl⟩ | ⟨a,b,c,rfl⟩
  · exact fun _ he ↦ he _ (move_image hu hd hp)
  exact exception_limit u a b c

end FiniteHilbert.Segre.Collision
