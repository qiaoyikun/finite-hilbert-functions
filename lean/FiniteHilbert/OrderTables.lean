import FiniteHilbert.ClosedLabels
import FiniteHilbert.Heights
import FiniteHilbert.OrbitTableCorrect

/-!
# The numerical columns and the finite diagrams of Paper I

Read a line as (classes, covers, lengths of maximal chains in arrows,
presentation dimension of the closed class). The last column combines
Propositions 3.1 and 3.2 with Theorem 6.3. In F4 the initial two is included
in a. In F10 the last two is in degree k. See 'Row' for the Hilbert functions.
-/
open HilbertModality
namespace FiniteHilbert.Orders
variable {H : HF}

def table : Row H → ℕ × ℕ × List ℕ × ℕ
  | .field | .f1 .. => (1, 0, [0], 0)
  | .f2 n s .. => (n, n-1, [n-1], (n-1)*s)
  | .f3 n _ => (n, n-1, [n-1], n-1)
  | .f4zero t _ => let a := t+1; (a, a-1, [a-1], a-1)
  | .f4one t _ => let a := t+1; (2*a+1, 3*a-1, [a+1], a-1)
  | .f4long t s .. => let a := t+1; (a*(a+3)/2, a^2+a-1, [2*a-1], s)
  | .f5 s _ => (3, 2, [2], s)
  | .f6 s _ => (5, 5, [3], s)
  | .f7short => (13, 22, [5], 2)
  | .f7long s _ => (14, 24, [5], s)
  | .f8a => (3, 2, [2], 1)
  | .f8b => (6, 6, [4], 2)
  | .f8c => (9, 10, [6], 3)
  | .f9zero | .f11a => (8, 9, [4,5], 3)
  | .f9tail s _ => (18, 31, [5,6], 2*(s+1))
  | .f10 m _ => let k := m+3; (6*k-2, 12*k-11, [k+3], 3*(k-1))
  | .f11b => (7, 6, [6], 5)
  | .f12 s _ => (10, 13, [6], 2*s)

/-- All four columns on the actual quotient. A length is counted even if it occurs
on just one maximal path. The dimension applies to every relatively closed orbit. -/
theorem table_correct (r : Row H) :
    Nat.card (Classes H) = (table r).1 ∧ coverCount (Classes H) = (table r).2.1 ∧
    (∀ j, HasLength (Classes H) j ↔ j ∈ (table r).2.2.1) ∧
    (∀ a : Classes H, ClosedOrbit a → Presentation.fiberDimension a = (table r).2.2.2) := by
  have h : table r = (r.numbers.1, r.numbers.2, r.heights, Recognition.least r) := by
    cases r <;> rfl
  rw [h]
  refine ⟨r.counts.vertices, r.counts.covers, r.hasLength_iff, fun a ha ↦ ?_⟩
  rw [(r.closed_iff a).mp ha, Row.smallestClass, r.dimension_eq, Recognition.least_eq]

/-- This links diagram labels, including the two branches of F5, to relative
Zariski closure. Reversing a specialization would reverse the inequality. -/
theorem namedOrder (r : Row H) (a b : Classes H) :
    let label := Calculator.display r
    ((label a = label b) ↔ a = b) ∧
      ((Calculator.result r).step (label a) (label b) ↔ Arrow a b) ∧
      ((Calculator.result r).reaches (label a) (label b) ↔ b ≤ a) :=
  ⟨(Calculator.display_injective r).eq_iff, Calculator.step_iff r a b,
    Calculator.reaches_iff r a b⟩

/-- The outgoing lists in the figures. The first component is the source. -/
def outgoing {n : ℕ} (D : SmallOrder n) : List (String × List String) :=
  List.ofFn fun i ↦ (D.name i, (D.children i).map D.name)

open Fixed

theorem arrows_f6 : outgoing f6 = [
    ("z(z-1)", ["z²", "z"]),
    ("z²", ["1"]),
    ("z", ["1"]),
    ("1", ["0"]),
    ("0", [])] := rfl

theorem arrows_f7short : outgoing f7short = [
    ("O*", ["C*", "R*", "O+"]),
    ("C*", ["C+", "D*"]),
    ("R*", ["R+", "D*"]),
    ("O+", ["C+", "R+", "O0"]),
    ("C+", ["C0", "Dw"]),
    ("R+", ["R0", "Dw"]),
    ("O0", ["C0", "R0", "Dw"]),
    ("D*", ["Dw"]),
    ("C0", ["Dv"]),
    ("R0", ["Dv"]),
    ("Dw", ["Dv"]),
    ("Dv", ["D0"]),
    ("D0", [])] := rfl

theorem arrows_f7long : outgoing f7long = [
    ("O*", ["C*", "R*", "O+"]),
    ("C*", ["C+", "D*"]),
    ("R*", ["R+", "D*"]),
    ("O+", ["C+", "R+", "O0"]),
    ("C+", ["C0", "Dw"]),
    ("R+", ["R0", "Dw"]),
    ("O0", ["C0", "R0", "Dw"]),
    ("D*", ["Dw", "D'"]),
    ("C0", ["Dv"]),
    ("R0", ["Dv"]),
    ("Dw", ["Dv"]),
    ("D'", ["Dv"]),
    ("Dv", ["D0"]),
    ("D0", [])] := rfl

theorem arrows_f8_1 : outgoing f8_1 = [
    ("S", ["D4"]),
    ("D4", ["T4"]),
    ("T4", [])] := rfl

theorem arrows_f8_2 : outgoing f8_2 = [
    ("S", ["D4"]),
    ("D4", ["D5", "T4"]),
    ("D5", ["T5"]),
    ("T4", ["T5"]),
    ("T5", ["T6"]),
    ("T6", [])] := rfl

theorem arrows_f8_3 : outgoing f8_3 = [
    ("S", ["D4"]),
    ("D4", ["D5", "T4"]),
    ("D5", ["D6", "T5"]),
    ("T4", ["T5"]),
    ("D6", ["T6"]),
    ("T5", ["T6"]),
    ("T6", ["T7"]),
    ("T7", ["T8"]),
    ("T8", [])] := rfl

theorem arrows_pencils : outgoing pencils = [
    ("O1", ["O2"]),
    ("O2", ["O3", "O4"]),
    ("O3", ["O5"]),
    ("O4", ["O5", "O7"]),
    ("O5", ["O6"]),
    ("O7", ["O8"]),
    ("O6", ["O8"]),
    ("O8", [])] := rfl

theorem arrows_f9tail : outgoing f9tail = [
    ("R2", ["R1", "A2"]),
    ("S1", ["D1", "S0", "B2"]),
    ("R1", ["R0", "A1"]),
    ("A2", ["A1", "B2"]),
    ("D1", ["D0", "Cg"]),
    ("S0", ["D0", "B1"]),
    ("R0", ["A0", "Cg"]),
    ("A1", ["A0", "Cg", "B1"]),
    ("B2", ["Cg", "B1"]),
    ("D0", ["Ct"]),
    ("A0", ["Ch", "B0"]),
    ("Cg", ["Ch", "Ct"]),
    ("B1", ["B0", "Ct"]),
    ("Ch", ["Ca"]),
    ("B0", ["Ca"]),
    ("Ct", ["Ca"]),
    ("Ca", ["C0"]),
    ("C0", [])] := rfl

theorem arrows_body : outgoing body = [
    ("22", ["21"]),
    ("21", ["20", "11"]),
    ("20", ["10"]),
    ("11", ["10"]),
    ("10", ["00"]),
    ("00", [])] := rfl

theorem arrows_terminal : outgoing terminal = [
    ("22+", ["21", "22-"]),
    ("21", ["20+", "11"]),
    ("22-", ["20+"]),
    ("20+", ["10+", "20-"]),
    ("11", ["10+"]),
    ("10+", ["00+", "10-"]),
    ("20-", ["10-"]),
    ("00+", ["00-"]),
    ("10-", ["00-"]),
    ("00-", [])] := rfl

theorem arrows_f12 : outgoing f12 = [
    ("S1", ["S0", "D1"]),
    ("S0", ["D0", "T2"]),
    ("D1", ["D0", "T2"]),
    ("D0", ["T1"]),
    ("T2", ["T1"]),
    ("T1", ["T0", "O2"]),
    ("T0", ["O1"]),
    ("O2", ["O1"]),
    ("O1", ["O0"]),
    ("O0", [])] := rfl

/-- In the last join the four labels with two refinements go to the plus sign. -/
theorem lastJoin :
    List.ofFn (fun i ↦ (body.name i, terminal.name (Ternary.lastIndex i))) =
      [("22", "22+"), ("21", "21"), ("20", "20+"),
       ("11", "11"), ("10", "10+"), ("00", "00+")] := rfl

end FiniteHilbert.Orders
