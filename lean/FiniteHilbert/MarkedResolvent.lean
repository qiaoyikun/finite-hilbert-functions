import FiniteHilbert.MarkedCounting
import FiniteHilbert.ScalarInvariant

/-! Coefficients generating the exact field of moduli, without choosing a mark. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

open FiniteHilbert.Parameters FiniteHilbert.Descent
variable (hd : 2 ≤ d) (k : Subfield ℂ) {P : ℕ → Prop} {i : Fin d}

def resolvent (u : Vec d) (P : ℕ → Prop) := Codes.pack (vectors u P)

theorem outer (u : Vec d) (P : ℕ → Prop) :
    (resolvent u P).natDegree = (vectors u P).card :=
  Codes.pack_degree _

theorem inner (u : Vec d) (P : ℕ → Prop) (j : ℕ) :
    ((resolvent u P).coeff j).natDegree ≤ (vectors u P).card * d := by
  simpa [resolvent] using Codes.inner_degree (vectors u P) j

theorem resolvent_map (σ : ℂ ≃+* ℂ) (u : Vec d) (P : ℕ → Prop) :
    resolvent (σ ∘ u) P = (resolvent u P).map (Polynomial.mapRingHom σ.toRingHom) := by
  rw [resolvent,resolvent,vectors_map,Codes.pack_map]

theorem resolvent_eq {H : HF} (D : Diagram H d) (hn : (vectors u P).Nonempty) :
    resolvent u P = resolvent v P ↔ D.map u = D.map v :=
  Codes.pack_injective.eq_iff.trans (complete D hn).symm

def coeffs (u : Vec d) (P : ℕ → Prop) (ij : Fin (d+1) × Fin (d*d+1)) : ℂ :=
  ((resolvent u P).coeff ij.1.val).coeff ij.2.val

theorem coeffs_map (σ : ℂ ≃+* ℂ) (u : Vec d) (P : ℕ → Prop) :
    coeffs (σ ∘ u) P = σ ∘ coeffs u P := by
  funext ij
  rw [coeffs,resolvent_map,Polynomial.coeff_map]
  exact Polynomial.coeff_map σ.toRingHom _

theorem coeffs_eq : coeffs u P = coeffs v P ↔ resolvent u P = resolvent v P := by
  refine ⟨fun h ↦ ?_,fun h ↦ funext fun ij ↦ by rw [coeffs,coeffs,h]⟩
  apply Polynomial.ext
  intro i
  by_cases hi : i ≤ d
  · apply Polynomial.ext
    intro j
    by_cases hj : j ≤ d*d
    · exact congrFun h (⟨i,by omega⟩,⟨j,by omega⟩)
    have he (w : Vec d) := coeff_eq_zero_of_natDegree_lt
      (((inner w P i).trans (Nat.mul_le_mul_right d (card_le w P))).trans_lt (lt_of_not_ge hj))
    rw [he,he]
  have he (w : Vec d) := coeff_eq_zero_of_natDegree_lt
    (((outer w P).trans_le (card_le w P)).trans_lt (lt_of_not_ge hi))
  rw [he,he]



theorem fixed (hn : (vectors u P).Nonempty) :
    StabilizerCoordinates ((relationDiagram hd).map u) (Set.range (coeffs u P)) := by
  intro σ
  rw [twist σ hd,eq_comm,← resolvent_eq _ hn,← coeffs_eq,coeffs_map,eq_comm]
  exact ⟨fun h z ⟨i,hi⟩ ↦ hi ▸ congrFun h i,fun h ↦ funext fun i ↦ h _ (Set.mem_range_self _)⟩

theorem moduli (hn : (vectors u P).Nonempty) :
    moduliField k ((relationDiagram hd).map u) =
      (IntermediateField.adjoin k (Set.range (coeffs u P))).toSubfield :=
  (fixed hd hn).moduli k

theorem parameters (hn : (vectors u P).Nonempty) :
    count k ((relationDiagram hd).map u) = trSize k (Set.range (coeffs u P)) :=
  (fixed hd hn).rank k (Set.finite_range _)

theorem output_moduli (hn : (vectors u P).Nonempty) :
    moduliField k ((outputDiagram hd).map u) =
      (IntermediateField.adjoin k (Set.range (coeffs u P))).toSubfield := by
  rw [output_vertex,moduli_eq hd,moduli hd k hn]

theorem output_parameters (hn : (vectors u P).Nonempty) :
    count k ((outputDiagram hd).map u) = trSize k (Set.range (coeffs u P)) := by
  rw [output_vertex,count_eq hd,parameters hd k hn]

end FiniteHilbert.BinaryForms.Marked
