import FiniteHilbert.SignedFields
import FiniteHilbert.IntegralTable

/-!
# Rational labels and integer normal forms in the monomial basis
-/
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open IntegralTable

inductive Label
  | pure
  | triple
  | plus
  | minus
  | regular (t : Option ℚ)
  deriving DecidableEq, Repr

noncomputable def Label.vertex : Label → Vertex
  | .pure => .pure
  | .triple => .triple
  | .plus => .plus
  | .minus => .minus
  | .regular t => .regular (t.map Rat.cast)

theorem Label.injective : Function.Injective Label.vertex := by
  intro a b
  cases a <;> cases b <;> simp [vertex]
  rename_i t s
  cases t <;> cases s <;> simp

theorem label_exists (v : Vertex) (hv : v.value ∈ (⊥ : Subfield ℂ)) :
    ∃ l : Label, l.vertex = v := by
  rcases v with _|_|_|_|(_|t)
  · exact ⟨.pure,rfl⟩
  · exact ⟨.triple,rfl⟩
  · exact ⟨.plus,rfl⟩
  · exact ⟨.minus,rfl⟩
  · exact ⟨.regular none,rfl⟩
  have h : t ∈ (Rat.castHom ℂ).fieldRange := (bot_le : (⊥ : Subfield ℂ) ≤ _) hv
  obtain ⟨r,hr⟩ := RingHom.mem_fieldRange.mp h
  exact ⟨.regular (some r),congrArg (fun z ↦ Vertex.regular (some z)) hr⟩

/-- Coefficients of xy² and y³ in the ordered basis x³, x²y. -/
structure Entries where
  u : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def Label.entries : Label → Entries
  | .pure => ⟨0,0,0,0⟩
  | .triple => ⟨-8,6,-32,24⟩
  | .plus => ⟨0,6,0,36⟩
  | .minus => ⟨-12,-6,0,0⟩
  | .regular none => ⟨0,0,-2,0⟩
  | .regular (some t) =>
    if t = 0 then ⟨-4,9,-16,36⟩
    else ⟨4*t.num*t.den,-3*(t.den : ℤ),-16*t.den*t.num^2,12*t.num*t.den⟩

def wordZ (a : Entries) : ℕ → ℕ → Entry (Fin 7)
  | 1,0 => atom 0
  | 0,1 => atom 1
  | 2,0 => atom 2
  | 1,1 => atom 3
  | 0,2 => atom 4
  | 3,0 => atom 5
  | 2,1 => atom 6
  | 1,2 => term a.u 5 ++ term a.v 6
  | 0,3 => term a.w 5 ++ term a.z 6
  | _,_ => []

def Label.table (l : Label) : IntegralTable :=
  number fun i j : Fin 7 ↦ wordZ l.entries (xp i+xp j) (yp i+yp j)

def Entries.matches (a : Entries) (p : Point) : Prop :=
  (a.u : ℂ) = p.sign-p.form.c ∧ (a.v : ℂ) = 2*p.form.b ∧
    (a.w : ℂ) = -2*p.form.d ∧ (a.z : ℂ) = 3*(p.form.c+p.sign)

theorem eval_wordZ {a : Entries} {p : Point} (ha : a.matches p) (i j : ℕ) :
    eval B (wordZ a i j) = word p i j := by
  unfold wordZ word
  split <;> simp only [eval_atom,eval_term,eval_nil,eval_append,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2]

end FiniteHilbert.BinaryPencil
