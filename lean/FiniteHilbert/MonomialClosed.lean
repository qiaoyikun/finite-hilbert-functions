import FiniteHilbert.MonomialAlphabet
import FiniteHilbert.MonomialFiltration
import FiniteHilbert.Components
import FiniteHilbert.SymmetricSquare
import Mathlib.Data.Sym.Card

/-!
# Closed orbits for arbitrary Hilbert functions

Every class degenerates inside its own Hilbert locus to a monomial
table. In particular there are only finitely many closed orbits, even
in positive modality.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial

variable {d n e : ℕ} {H : HF} {β : Law d}

/-- Labels of a monomial quotient, omitting the unit. Divisor closure
is imposed only for nonempty words. -/
structure Table (n e : ℕ) (β : Law d) where
  label : Fin d → Word n
  injective : Function.Injective label
  pos : ∀ i, 0 < (label i).card
  bound : ∀ i, (label i).card ≤ e
  divisor : ∀ i u v, u ≠ 0 → v ≠ 0 → u + v = label i → ∃ j, label j = v
  coord : ∀ i j k, lawCoordinates β (i,j,k) = if label i + label j = label k then 1 else 0

def Alphabet.table (A : Alphabet n e β) : Table n e A.limit where
  label := A.word
  injective := A.word_injective
  pos := A.word_pos
  bound := A.word_degree
  divisor i u v hu hv he := (A.word_iff v).mp
    (A.divisor hu hv (by rw [he]; exact A.word_standard i))
  coord := A.limit_coord

theorem below (a : Classes H) :
    ∃ b : Locus H, ofLaw b ≤ a ∧ Nonempty (Table (embDim H) (lastDegree H) b.val) := by
  obtain ⟨A⟩ := minimal_alphabet a
  let b : Locus H := ⟨A.limit,A.limit_mem (rep a).property⟩
  have h := (ofLaw_le_iff (rep a) b).mpr A.specializes
  rw [ofLaw_rep] at h
  exact ⟨b,h,⟨A.table⟩⟩

theorem of_closed {a : Classes H} (ha : ClosedOrbit a) :
    ∃ b : Locus H, ofLaw b = a ∧ Nonempty (Table (embDim H) (lastDegree H) b.val) := by
  obtain ⟨b,hb,ht⟩ := below a
  exact ⟨b,le_antisymm hb ((closedOrbit_iff a).mp ha hb),ht⟩

/-- One entry per unordered pair, either zero or a basis vector. -/
abbrev Code (d : ℕ) := Sym2 (Fin d) → Option (Fin d)

def decode (d : ℕ) : Option (Fin d) → Vec d
  | none => 0
  | some k => basisVector k

theorem Table.code (T : Table n e β) :
    ∃ c : Code d, ∀ i j, β (basisVector i) (basisVector j) = decode d (c s(i,j)) := by
  let sum : Sym2 (Fin d) → Word n :=
    Sym2.lift ⟨fun i j ↦ T.label i + T.label j,fun _ _ ↦ add_comm _ _⟩
  have h (s : Sym2 (Fin d)) : ∃ o : Option (Fin d), ∀ k,
      (if sum s = T.label k then (1 : ℂ) else 0) = decode d o k := by
    by_cases he : ∃ j, T.label j = sum s
    · obtain ⟨j,hj⟩ := he
      refine ⟨some j,fun k ↦ ?_⟩
      simp only [← hj,T.injective.eq_iff,decode,basisVector,Pi.single_apply,eq_comm (a := j)]
    exact ⟨none,fun k ↦ if_neg fun h ↦ he ⟨k,h.symm⟩⟩
  choose c hc using h
  refine ⟨c,fun i j ↦ funext fun k ↦ ?_⟩
  exact (T.coord i j k).trans (hc s(i,j) k)

def closedCode (H : HF) : {a : Classes H // ClosedOrbit a} → Code (radicalDim H) :=
  fun a ↦ (Classical.choice (of_closed a.property).choose_spec.2).code.choose

theorem closedCode_injective (H : HF) : Function.Injective (closedCode H) := by
  intro a b he
  let α := (of_closed a.property).choose
  let γ := (of_closed b.property).choose
  have h₁ (i j) : α.val (basisVector i) (basisVector j) =
      decode _ (closedCode H a s(i,j)) :=
    (Classical.choice (of_closed a.property).choose_spec.2).code.choose_spec i j
  have h₂ (i j) : γ.val (basisVector i) (basisVector j) =
      decode _ (closedCode H b s(i,j)) :=
    (Classical.choice (of_closed b.property).choose_spec.2).code.choose_spec i j
  have h : α = γ := Subtype.ext (SymSq.product_ext fun i j ↦ by rw [h₁,h₂,he])
  exact Subtype.ext ((of_closed a.property).choose_spec.1.symm.trans
    ((congrArg ofLaw h).trans (of_closed b.property).choose_spec.1))

theorem closed_finite (H : HF) : Finite {a : Classes H // ClosedOrbit a} :=
  Finite.of_injective (closedCode H) (closedCode_injective H)

theorem closed_bound (H : HF) :
    Nat.card {a : Classes H // ClosedOrbit a} ≤
      (radicalDim H + 1) ^ ((radicalDim H + 1).choose 2) := by
  apply (Nat.card_le_card_of_injective _ (closedCode_injective H)).trans_eq
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option,Sym2.card,Fintype.card_fin]

end FiniteHilbert.Monomial
