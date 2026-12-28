import FiniteHilbert.DiagramPredicate
import FiniteHilbert.DiagramLanguage

/-!
# Constructibility of first-order conditions on labelled diagrams
-/

noncomputable section
open HilbertModality FirstOrder FiniteHilbert.Moduli
namespace FiniteHilbert.Diagrams

variable {H : HF} {n m : ℕ}

theorem symbol_test (r : Symbol m) (i : Fin m → Fin n) :
    Testable (fun x : Fin n → Classes H ↦ interpret r (x ∘ i)) := by
  cases r with
  | le => exact Testable.binary (specialization_graph H).flip (i 0) (i 1)
  | arrow => exact Testable.binary (hasse_graph H) (i 0) (i 1)
  | dimension j => exact Testable.unary (constructible_stratum H j) (i 0)

theorem formula_test (p : language.BoundedFormula Empty n) :
    Testable (fun x : Fin n → Classes H ↦ p.Realize default x) := by
  induction p with
  | falsum =>
    intro _ _ _ _
    exact ⟨∅,constructible_empty,fun _ _ _ ↦ Iff.rfl⟩
  | @equal l t u =>
    obtain ⟨i,hi⟩ := term_index (H := H) t
    obtain ⟨j,hj⟩ := term_index (H := H) u
    refine Testable.congr (Testable.binary (isomorphism_graph H) i j) ?_
    intro x
    rw [Language.BoundedFormula.Realize,hi,hj]
  | @rel l r symb ts =>
    choose i hi using fun a ↦ term_index (H := H) (ts a)
    refine Testable.congr (symbol_test (H := H) symb i) ?_
    intro x
    rw [Language.BoundedFormula.Realize,
      show (fun a ↦ (ts a).realize (Sum.elim default x)) = x ∘ i from
        funext (fun a ↦ hi a x)]
    rfl
  | imp p q ih jh => exact ih.imp jh
  | all p ih => exact ih.all

theorem formula_locus (p : language.BoundedFormula Empty (n+1)) (x : Fin n → Classes H) :
    Constructible {a | p.Realize default (Fin.snoc x a)} :=
  Testable.last (formula_test p) x

end FiniteHilbert.Diagrams
