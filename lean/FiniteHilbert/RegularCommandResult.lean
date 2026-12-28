import FiniteHilbert.RegularCommandSources

/-! Uniform correctness of the fast counts and the diagram, without choosing roots in the algorithm. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m : ℕ} {v : List ℕ}
open Four
variable {c : RegCommand}

def RegCommand.counts : RegCommand → ℕ × ℕ
  | .simple n _ => simpleStats n
  | .cyclic n m _ _ => pairStats n m

def RegCommand.keys : RegCommand → List RegKey
  | .simple n _ => simpleKeys n
  | .cyclic n m _ _ => cyclicKeys n m

theorem RegCommand.counts_correct {x : Classes [1,c.size,2]} (hx : c.Source x) :
    c.counts = ((regularBelow x).ncard,inside (regularBelow x)) := by
  cases c with
  | simple n hn =>
    obtain ⟨u,hu,h⟩ := hx
    exact simpleStats_spec hn hu h
  | cyclic n m hm hl =>
    cases hx
    exact pairStats_spec hm hl

theorem RegCommand.diagram {x : Classes [1,c.size,2]} (hx : c.Source x) :
    DiagramCorrect x c.keys c.counts := by
  cases c with
  | simple n hn =>
    obtain ⟨u,hu,h⟩ := hx
    exact simpleDiagram_correct hn hu h
  | cyclic n m hm hl =>
    cases hx
    exact cyclicDiagram_correct hm hl

theorem RegCommand.sizes (c : RegCommand) : keySizes c.size c.keys = c.counts := by
  obtain ⟨x,h⟩ := c.realized
  exact (diagram h).2.2.1

end FiniteHilbert.Segre.Collision
