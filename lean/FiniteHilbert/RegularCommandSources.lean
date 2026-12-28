import FiniteHilbert.RegularCommand
import FiniteHilbert.DiagonalClasses

/-! Every accepted query describes an inhabited family of algebra classes. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m : ℕ} {v : List ℕ}
open Four

def RegCommand.size : RegCommand → ℕ
  | .simple n _ | .cyclic n _ _ _ => n

def RegCommand.Source : (c : RegCommand) → Classes [1,c.size,2] → Prop
  | .simple n _,x => ∃ u : Vec n, Function.Injective u ∧ Represents (singles u) x
  | .cyclic _ _ hm hl,x => x = cyclicPair hm hl

theorem RegCommand.realized (c : RegCommand) :
    ∃ x : Classes [1,c.size,2], c.Source x := by
  cases c with
  | simple n hn =>
    let u : Vec n := fun i ↦ i.val
    have hu : Function.Injective u := fun _ _ h ↦ Fin.ext (Nat.cast_injective (R := ℂ) h)
    exact ⟨Diagonal.ofSlopes hn hu,u,hu,Diagonal.represents hn hu⟩
  | cyclic n m hm hl => exact ⟨cyclicPair hm hl,rfl⟩

theorem RegCommand.regular (c : RegCommand) (x : Classes [1,c.size,2]) (hx : c.Source x) :
    x ∉ SingularPencil.locus c.size := by
  cases c with
  | simple n hn =>
    obtain ⟨u,hu,h⟩ := hx
    exact h.regular
  | cyclic n m hm hl =>
    cases hx
    exact (pair_rep _ _).regular

end FiniteHilbert.Segre.Collision
