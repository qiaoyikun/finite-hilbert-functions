import HilbertModality.FiniteShape
import FiniteHilbert.Layers

/-!
# The table of Theorem 1.1

The index of a row is the Hilbert function itself. The cases refine
the companion's finite list where the diagram changes. In F4 we write
a = t+1. In F10 there are m+1 ordinary layers and k = m+3.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

inductive Row : HF → Type where
  | field : Row [1]
  | f1 (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e) : Row (fullSequence n e)
  | f2 (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) : Row ([1,n] ++ block 1 s)
  | f3 (n : ℕ) (hn : 3 ≤ n) : Row [1,n,(n+1).choose 2 - 1]
  | f4zero (t : ℕ) (ht : 1 ≤ t) : Row ([1,2] ++ block 2 t)
  | f4one (t : ℕ) (ht : 1 ≤ t) : Row ([1,2] ++ block 2 t ++ [1])
  | f4long (t s : ℕ) (ht : 1 ≤ t) (hs : 2*t ≤ s) : Row ([1,2] ++ block 2 t ++ block 1 s)
  | f5 (s : ℕ) (hs : 1 ≤ s) : Row ([1,2,3] ++ block 1 s)
  | f6 (s : ℕ) (hs : 2 ≤ s) : Row ([1,2,3,4] ++ block 1 s)
  | f7short : Row [1,2,3,2,1,1]
  | f7long (s : ℕ) (hs : 4 ≤ s) : Row ([1,2,3,2] ++ block 1 s)
  | f8a : Row [1,2,3,3]
  | f8b : Row [1,2,3,3,3]
  | f8c : Row [1,2,3,3,3,3]
  | f9zero : Row [1,3,2]
  | f9tail (s : ℕ) (hs : 1 ≤ s) : Row ([1,3,2] ++ block 1 s)
  | f10 (m : ℕ) (hm : (m+2) % 3 ≠ 1) : Row ([1,3] ++ block 2 (m+2))
  | f11a : Row [1,3,4]
  | f11b : Row [1,3,5,7]
  | f12 (s : ℕ) (hs : 2 ≤ s) : Row ([1,3,6] ++ block 1 s)

namespace Row

variable {H : HF}

theorem shape (r : Row H) : FiniteShape H := by
  cases r with
  | field => exact .field
  | f1 n e hn he => exact .f1 n e hn he
  | f2 n s hn hs => exact .f2 n s hn hs
  | f3 n hn => exact .f3 n hn
  | f4zero t ht => simpa [block] using FiniteShape.f4 t 0 ht (.inl rfl)
  | f4one t ht => exact .f4 t 1 ht (.inr (.inl rfl))
  | f4long t s ht hs => exact .f4 t s ht (.inr (.inr hs))
  | f5 s hs => exact .f5 s hs
  | f6 s hs => exact .f6 s hs
  | f7short => exact .f7 2 (.inl rfl)
  | f7long s hs => exact .f7 s (.inr hs)
  | f8a => exact .f8 1 le_rfl (by decide)
  | f8b => exact .f8 2 (by decide) (by decide)
  | f8c => exact .f8 3 (by decide) le_rfl
  | f9zero => exact .f9 0
  | f9tail s _ => exact .f9 s
  | f10 m hm => exact .f10 (m+2) (by omega) hm
  | f11a => exact .f11a
  | f11b => exact .f11b
  | f12 s hs => exact .f12 s hs

theorem complete : Nonempty (Row H) ↔ FiniteShape H := by
  refine ⟨fun ⟨r⟩ ↦ r.shape, ?_⟩
  intro h
  cases h with
  | field => exact ⟨.field⟩
  | f1 n e hn he => exact ⟨.f1 n e hn he⟩
  | f2 n s hn hs => exact ⟨.f2 n s hn hs⟩
  | f3 n hn => exact ⟨.f3 n hn⟩
  | f4 t s ht hs =>
    rcases hs with rfl | rfl | hs
    · simpa [block] using (show Nonempty (Row _) from ⟨f4zero t ht⟩)
    · exact ⟨.f4one t ht⟩
    · exact ⟨.f4long t s ht hs⟩
  | f5 s hs => exact ⟨.f5 s hs⟩
  | f6 s hs => exact ⟨.f6 s hs⟩
  | f7 s hs =>
    rcases hs with rfl | hs
    · exact ⟨.f7short⟩
    · exact ⟨.f7long s hs⟩
  | f8 u hl hu =>
    rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl
    · exact ⟨.f8a⟩
    · exact ⟨.f8b⟩
    · exact ⟨.f8c⟩
  | f9 s =>
    cases s
    · exact ⟨.f9zero⟩
    · exact ⟨.f9tail _ (by omega)⟩
  | f10 t ht hm =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact ⟨.f10 m hm⟩
  | f11a => exact ⟨.f11a⟩
  | f11b => exact ⟨.f11b⟩
  | f12 s hs => exact ⟨.f12 s hs⟩

def diagram : Row H → Diagram
  | .field | .f1 .. => .of (Fin 1)
  | .f2 n _ _ _ | .f3 n _ => .of (Fin n)
  | .f4zero t _ => .of (Fin (t+1))
  | .f4one t _ => (Binary.ladder t).toDiagram
  | .f4long t _ _ _ => (Binary.triangle t).toDiagram
  | .f5 .. => .of (Fin 3)
  | .f6 .. => .of Fixed.f6.Vertex
  | .f7short => .of Fixed.f7short.Vertex
  | .f7long .. => .of Fixed.f7long.Vertex
  | .f8a => .of Fixed.f8_1.Vertex
  | .f8b => .of Fixed.f8_2.Vertex
  | .f8c => .of Fixed.f8_3.Vertex
  | .f9zero | .f11a => .of Fixed.pencils.Vertex
  | .f9tail .. => .of Fixed.f9tail.Vertex
  | .f10 m _ => (Ternary.layers m).toDiagram
  | .f11b => .of (Fin 7)
  | .f12 .. => .of Fixed.f12.Vertex

/-- The two numbers in the table, defined independently of the order. -/
def numbers : Row H → ℕ × ℕ
  | .field | .f1 .. => (1, 0)
  | .f2 n _ _ _ | .f3 n _ => (n, n-1)
  | .f4zero t _ => (t+1, t)
  | .f4one t _ => (2*(t+1)+1, 3*(t+1)-1)
  | .f4long t _ _ _ => ((t+1)*(t+4)/2, (t+1)^2+(t+1)-1)
  | .f5 .. => (3, 2)
  | .f6 .. => (5, 5)
  | .f7short => (13, 22)
  | .f7long .. => (14, 24)
  | .f8a => (3, 2)
  | .f8b => (6, 6)
  | .f8c => (9, 10)
  | .f9zero | .f11a => (8, 9)
  | .f9tail .. => (18, 31)
  | .f10 m _ => (6*(m+3)-2, 12*(m+3)-11)
  | .f11b => (7, 6)
  | .f12 .. => (10, 13)

def peaks : Row H → ℕ
  | .f9tail .. => 2
  | _ => 1

end Row
/-- Statistics that are preserved by an order isomorphism. -/
structure Statistics (P : Type*) [PartialOrder P] (n : ℕ × ℕ) (k : ℕ) : Prop where
  vertices : Nat.card P = n.1
  covers : coverCount P = n.2
  minima : Nat.card {x : P // IsMin x} = 1
  maxima : Nat.card {x : P // IsMax x} = k

namespace Statistics

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {n : ℕ × ℕ} {k : ℕ}

theorem transport (e : P ≃o Q) (h : Statistics P n k) : Statistics Q n k :=
  ⟨(Nat.card_congr e.symm.toEquiv).trans h.vertices, (coverCount_congr e.symm).trans h.covers,
    (Nat.card_congr (minimaEquiv e.symm)).trans h.minima,
    (Nat.card_congr (maximaEquiv e.symm)).trans h.maxima⟩

theorem chain (a : ℕ) (h : 1 ≤ a) : Statistics (Fin a) (a, a-1) 1 := by
  cases a with
  | zero => omega
  | succ a =>
    exact ⟨Nat.card_fin _, chain_coverCount _, one_min_of_bottom 0 Fin.zero_le,
      one_max_of_top _ Fin.le_last⟩

theorem small {a b : ℕ} (D : SmallOrder a) (he : coverCount D.Vertex = b)
    {i j : Fin a} (hb : ∀ x, D.enum i ≤ x) (ht : ∀ x, x ≤ D.enum j) :
    Statistics D.Vertex (a, b) 1 :=
  ⟨D.vertices, he, one_min_of_bottom _ hb, one_max_of_top _ ht⟩

theorem stack {A : Type} [PartialOrder A] {p : A} (S : Stack p) {a b : ℕ}
    (h : Nat.card S.V = a ∧ coverCount S.V = b) : Statistics S.V (a,b) 1 :=
  ⟨h.1, h.2, one_min_of_bottom _ S.bottom, one_max_of_top _ S.top⟩

end Statistics

open Fixed Statistics in
/-- Every diagram in the table, with its exact vertex and edge counts and extrema. -/
theorem Row.statistics {H : HF} (r : Row H) : Statistics r.diagram.V r.numbers r.peaks := by
  cases r with
  | field | f1 => exact chain 1 le_rfl
  | f2 n s hn hs => exact chain n (by omega)
  | f3 n hn => exact chain n (by omega)
  | f4zero t ht => exact chain (t+1) (by omega)
  | f4one t ht => exact stack _ (Binary.ladder_counts t)
  | f4long t s ht hs => exact stack _ (Binary.triangle_counts t)
  | f5 => exact chain 3 (by decide)
  | f6 => exact small Fixed.f6 f6_covers f6_bottom f6_top
  | f7short => exact small Fixed.f7short f7short_covers f7short_bottom f7short_top
  | f7long => exact small Fixed.f7long f7long_covers f7long_bottom f7long_top
  | f8a => exact small Fixed.f8_1 f8_1_covers f8_1_bottom f8_1_top
  | f8b => exact small Fixed.f8_2 f8_2_covers f8_2_bottom f8_2_top
  | f8c => exact small Fixed.f8_3 f8_3_covers f8_3_bottom f8_3_top
  | f9zero | f11a => exact small Fixed.pencils pencils_covers pencils_bottom pencils_top
  | f9tail =>
    exact ⟨Fixed.f9tail.vertices, f9tail_covers, one_min_of_bottom _ f9tail_bottom, f9tail_maxima⟩
  | f10 m hm => exact stack _ (Ternary.counts m)
  | f11b => exact chain 7 (by decide)
  | f12 => exact small Fixed.f12 f12_covers f12_bottom f12_top

end FiniteHilbert
