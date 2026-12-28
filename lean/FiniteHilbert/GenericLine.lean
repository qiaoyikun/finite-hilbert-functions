import FiniteHilbert.GenericFormula

/-!
# A single rational expression off finitely many algebraic values
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {P : (Fin 1 → ℂ) → Prop}

def univariate (p : MvPolynomial (Fin 1) k) : Polynomial k :=
  aeval (fun _ ↦ (Polynomial.X : Polynomial k)) p

theorem univariate_eval (p : MvPolynomial (Fin 1) k) (u : Fin 1 → ℂ) :
    Polynomial.aeval (u 0) (univariate p) = aeval u p := by
  unfold univariate
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,aeval_C]
    exact AlgHom.commutes _ _
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,aeval_X,aeval_X,Polynomial.aeval_X,Fin.eq_zero i]

theorem univariate_ne_zero {p : MvPolynomial (Fin 1) k} (hp : p ≠ 0) :
    univariate p ≠ 0 := by
  have h : Generically k (fun u : Fin 1 → ℂ ↦ aeval u p ≠ 0) := ⟨p,hp,fun _ he ↦ he⟩
  obtain ⟨_,_,hu⟩ := h.integral
  intro he
  rw [← univariate_eval,he,map_zero] at hu
  exact hu rfl

theorem Generically.line (h : Generically k P) :
    ∃ s : Set ℂ, s.Finite ∧ (∀ t ∈ s, IsAlgebraic k t) ∧
      ∀ u : Fin 1 → ℂ, u 0 ∉ s → P u := by
  obtain ⟨g,hg,he⟩ := h
  have hn := univariate_ne_zero hg
  let q := (univariate g).map (algebraMap k ℂ)
  refine ⟨_,Polynomial.finite_setOf_isRoot (show q ≠ 0 from Polynomial.map_ne_zero hn),?_,?_⟩
  · intro t ht
    exact ⟨_,hn,(Polynomial.eval_map_algebraMap _ _).symm.trans ht⟩
  intro u hu
  exact he u fun heq ↦ hu ((Polynomial.eval_map_algebraMap _ _).trans
    ((univariate_eval g u).trans heq))

theorem Generically.transcendental (h : Generically k P) {u : Fin 1 → ℂ}
    (hu : Transcendental k (u 0)) : P u := by
  obtain ⟨s,_,hs,hp⟩ := h.line
  exact hp u fun h ↦ hu (hs _ h)

end FiniteHilbert.Parameters
