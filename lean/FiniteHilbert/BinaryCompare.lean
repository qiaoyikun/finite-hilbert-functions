import FiniteHilbert.RootSolutions
import FiniteHilbert.BinaryDiagramAll

/-!
# Comparing two split binary divisors over a coefficient field

All executable predicates use exact arithmetic. Their specifications
use the original isomorphism and degeneration relations on algebras.
-/

open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [Field K] [DecidableEq K]
  {H : HF} (D : Diagram H d) (ι : K →+* ℂ)

def agrees (u v : Fin d → K) := decide (solutions u v).Nonempty

def sharesLabel (u v : Fin d → K) := decide (∃ k ∈ labels u, k ∈ labels v)

def specialises (u v : Fin d → K) :=
  agrees u v || (points v).card == 1 || ((points v).card == 2 && sharesLabel u v)

def coversStep (u v : Fin d → K) :=
  ((points u).card == 2 && (points v).card == 1) ||
    (decide (3 ≤ (points u).card) && (points v).card == 2 && sharesLabel u v)

noncomputable def Diagram.vertex (u : Fin d → K) := D.map (ι ∘ u)

theorem Diagram.agrees_iff (u v : Fin d → K) :
    agrees u v = true ↔ D.vertex ι u = D.vertex ι v := by
  rw [agrees,decide_eq_true_eq,vertex,vertex,D.same]
  exact solutions_nonempty ι u v

omit [DecidableEq K] in
theorem Diagram.matches_over_field (u v : Fin d → K) :
    D.vertex ι u = D.vertex ι v ↔ ∃ σ : Equiv.Perm (Fin d), Mobius u (v ∘ σ) := by
  rw [vertex,vertex,D.same]
  exact exists_congr fun σ ↦ descent ι u (v ∘ σ)

theorem sharesLabel_iff (u v : Fin d → K) :
    sharesLabel u v = true ↔ Overlap (ι ∘ u) (ι ∘ v) := by
  rw [sharesLabel,decide_eq_true_eq,Overlap,sizes_lift,sizes_lift]

theorem Diagram.specialises_iff (u v : Fin d → K) :
    specialises u v = true ↔ D.vertex ι v ≤ D.vertex ι u := by
  simp only [specialises,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,D.agrees_iff ι,
    sharesLabel_iff ι,vertex,D.order,distinct_lift,or_assoc]

theorem Diagram.coversStep_iff (u v : Fin d → K) :
    coversStep u v = true ↔ Arrow (D.vertex ι u) (D.vertex ι v) := by
  simp only [coversStep,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    sharesLabel_iff ι,vertex,D.arrow,distinct_lift,and_assoc]

end FiniteHilbert.BinaryForms
