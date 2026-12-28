import FiniteHilbert.Fixed
import FiniteHilbert.Stack

/-!
# The F10 diagram

In each ordinary layer the labels are 22, 21, 20, 11, 10, 00.
At the transition into the last layer the four labels that split go
to their plus versions. See the table in Proposition 5.2.
-/

noncomputable section
namespace FiniteHilbert.Ternary

open Fixed

def lastIndex : Fin 6 → Fin 10 := ![0, 1, 3, 4, 5, 7]

def lastStep : Link body.Vertex terminal.Vertex where
  send x := terminal.enum (lastIndex x.idx)
  strict := by
    have hc : ∀ i j, i ∈ body.below j → lastIndex i ∈ terminal.below (lastIndex j) := by
      decide
    exact fun x y h ↦ (terminal.lt_iff _ _).mpr (hc _ _ ((body.lt_iff _ _).mp h))

def repeatStep : Link body.Vertex body.Vertex := ⟨id, fun _ _ h ↦ h⟩

def lastLayer : Stack (terminal.enum 0) :=
  Stack.single _ terminal_top _ terminal_bottom

/-- m additional ordinary layers before the last two layers, so k = m+3. -/
def layers : ℕ → Stack (body.enum 0)
  | 0 => lastLayer.prepend lastStep body_top rfl
  | m+1 => (layers m).prepend repeatStep body_top rfl

theorem counts (m : ℕ) :
    Nat.card (layers m).V = 6*(m+3)-2 ∧ coverCount (layers m).V = 12*(m+3)-11 := by
  induction m with
  | zero =>
    rw [layers, Stack.covers, Stack.vertices, body.vertices, body_covers]
    change 6 + Nat.card terminal.Vertex = _ ∧ 6 + coverCount terminal.Vertex + 6 = _
    rw [terminal.vertices, terminal_covers]
    decide
  | succ m ih =>
    rw [layers, Stack.covers, Stack.vertices, body.vertices, body_covers]
    omega

end FiniteHilbert.Ternary
