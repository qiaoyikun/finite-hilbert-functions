import FiniteHilbert.MomentFast
import FiniteHilbert.OrderAnswer

/-! The two orders and both cover relations for forms of arbitrary splitting type. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}
variable {H : HilbertModality.HF}
open scoped Classical

def Incidence.leTest (s t : Incidence d) (same : Bool) : Bool :=
  same || t.count == 1 || (t.count == 2 && s.common t)

def Incidence.edge (s t : Incidence d) : Bool :=
  (s.count == 2 && t.count == 1) ||
    (decide (3 ≤ s.count) && t.count == 2 && s.common t)

theorem leTest_iff (D : BinaryForms.Diagram H d) {same : Bool}
    (he : same = true ↔ D.map u = D.map v) :
    (incidence u).leTest (incidence v) same = true ↔ D.map v ≤ D.map u := by
  simp only [Incidence.leTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,he,
    common_iff,D.order,or_assoc]
  rfl

theorem edge_iff (D : BinaryForms.Diagram H d) :
    (incidence u).edge (incidence v) = true ↔ Arrow (D.map u) (D.map v) := by
  simp only [Incidence.edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,common_iff,D.arrow,and_assoc]
  rfl

def System.answer (S T : System d K) : OrderAnswer :=
  let s := S.incidence
  let t := T.incidence
  OrderAnswer.ofTests Incidence.leTest Incidence.edge s t (S.compareAt T s t)

theorem Represents.answer (h : Represents φ S u) (g : Represents φ T v)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    (S.answer T).Correct (D.map (-u)) (D.map (-v)) := by
  simp only [System.answer,h.incidence,g.incidence]
  have he := h.compareAt g D hd
  exact ⟨he,leTest_iff D he,leTest_iff D (he.trans eq_comm),edge_iff D,edge_iff D⟩

end FiniteHilbert.Moments
