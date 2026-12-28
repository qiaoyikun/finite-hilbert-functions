import FiniteHilbert.RegularCommandResult

/-! Identify the actual source vertex even when it is not first in the enumeration. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m : ℕ} {v : List ℕ}
open Four
variable {c : RegCommand}

def RegCommand.top : RegCommand → RegKey
  | .simple n _ => simpleTop n
  | .cyclic n m _ _ => topKey n m

theorem RegCommand.model {x : Classes [1,c.size,2]} (hx : c.Source x) :
    ∃ D : KeyModel x c.keys, ∀ a, a.val = x → D.code a = c.top := by
  cases c with
  | simple n hn =>
    obtain ⟨u,hu,h⟩ := hx
    exact simpleKeyModel_top hn hu h
  | cyclic n m hm hl =>
    cases hx
    exact cyclicKeyModel hm hl

theorem RegCommand.top_mem (c : RegCommand) : c.top ∈ c.keys := by
  obtain ⟨x,h⟩ := c.realized
  obtain ⟨D,hD⟩ := model h
  let a : regularBelow x := ⟨x,le_rfl,c.regular x h⟩
  exact (D.keys _).mpr ⟨a,(hD a rfl).symm⟩

end FiniteHilbert.Segre.Collision
