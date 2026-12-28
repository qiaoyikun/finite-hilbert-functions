import FiniteHilbert.RecognitionTheorem

/-!
# Which subsets of the numerical data identify a Hilbert function?

Include the presentation dimension as a sixth possible observation.
A determining set is required to work on every nonempty finite stratum.
-/

noncomputable section
open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

variable {K : HF}

inductive Datum where
  | length
  | vertices
  | covers
  | law
  | aut
  | presentation
  deriving DecidableEq, Repr

open Datum

def value (a : Classes H) : Datum → ℕ
  | .length => H.sum
  | .vertices => Nat.card (Classes H)
  | .covers => coverCount (Classes H)
  | .law => orbitDimension a
  | .aut => derivations a
  | .presentation => Presentation.fiberDimension a

def Determines (S : Set Datum) : Prop :=
  ∀ {H K : HF} {a : Classes H} {b : Classes K},
    Finite (Classes H) → Finite (Classes K) → ClosedOrbit a → ClosedOrbit b →
    (∀ u ∈ S, value a u = value b u) → H = K

def Sufficient (S : Set Datum) : Prop :=
  (vertices ∈ S ∨ covers ∈ S) ∧
    ((length ∈ S ∧ aut ∈ S) ∨ (length ∈ S ∧ law ∈ S) ∨ (law ∈ S ∧ aut ∈ S))

theorem Sufficient.determines {S : Set Datum} (h : Sufficient S) : Determines S := by
  intro H K a b hf hg ha hb he
  obtain ⟨q,hq⟩ : ∃ q : Kind, q.get (Length.size H) = q.get (Length.size K) := by
    rcases h.1 with hc | hc
    · exact ⟨.classes,he _ hc⟩
    exact ⟨.covers,he _ hc⟩
  rcases h.2 with ⟨hl,hr⟩ | ⟨hl,ho⟩ | ⟨ho,hr⟩
  · apply unique (q := q) (z := .lengthAut) hf hg ha hb
    exact Prod.ext (he _ hl) (Prod.ext hq (he _ hr))
  · apply unique (q := q) (z := .lengthOrbit) hf hg ha hb
    exact Prod.ext (he _ hl) (Prod.ext hq (he _ ho))
  exact from_dimensions q hf hg ha hb hq (he _ ho) (he _ hr)

def rowValue (r : Row H) : Datum → ℕ
  | .length => width r + 1
  | .vertices => r.numbers.1
  | .covers => r.numbers.2
  | .law => width r ^ 2 - (width r + excess r)
  | .aut => width r + excess r
  | .presentation => least r

theorem value_eq (r : Row H) (u : Datum) :
    value r.smallestClass u = rowValue r u := by
  cases u
  · exact length_eq r
  · exact r.counts.vertices
  · exact r.counts.covers
  · have he := closed_orbit r
    rw [closed_derivations] at he
    simp only [value,rowValue]
    omega
  · exact closed_derivations r
  exact (r.dimension_eq r.smallest).trans (least_eq r)

theorem Determines.rows {S : Set Datum} (h : Determines S) (r : Row H) (s : Row K)
    (he : ∀ u ∈ S, rowValue r u = rowValue s u) : H = K := by
  refine h ((classification_theorem H).1.mpr ⟨r⟩).2 ((classification_theorem K).1.mpr ⟨s⟩).2
    ((r.closed_iff _).mpr rfl) ((s.closed_iff _).mpr rfl) ?_
  intro u hu
  rw [value_eq,value_eq,he u hu]

end FiniteHilbert.Recognition
