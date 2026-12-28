import FiniteHilbert.QuarticOrder
import FiniteHilbert.ConjugateOrder
import FiniteHilbert.ScalarConjugate

/-!
# A representative in a fixed basis, commuting with all automorphisms

For the four constant vertices first shear by one. Every other
normal form already belongs to the x⁴ chart.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Moduli
namespace FiniteHilbert.TerminalQuartic

open Vertex

def Vertex.move (σ : ℂ ≃+* ℂ) : Vertex → Vertex
  | regular t => regular (t.map σ)
  | v => v

/-- The scalar used for field adjunction. It need not separate the
constant vertices. -/
def Vertex.value : Vertex → ℂ
  | regular (some t) => t
  | _ => 0

theorem Vertex.move_eq (v : Vertex) (σ : ℂ ≃+* ℂ) :
    v.move σ = v ↔ σ v.value = v.value := by
  cases v with
  | regular t => cases t <;> simp [move,value]
  | _ => simp [move,value]

def Vertex.point : Vertex → Q
  | regular (some t) => Q.regular (some t)
  | v => v.form.shear 1

theorem Vertex.point_has (v : Vertex) : Has (diagram v).out.val v.point := by
  cases v with
  | regular t =>
    cases t with
    | none => exact (diagram_has _).shear _
    | some _ => exact diagram_has _
  | _ => exact (diagram_has _).shear _

theorem Vertex.point_nonzero (v : Vertex) : v.point.a ≠ 0 := by
  cases v with
  | regular t =>
    cases t with
    | none => norm_num [point,form,Q.regular,Q.shear,normal]
    | some t =>
      simp only [point,Q.regular]
      split <;> simp_all [normal]
  | _ => norm_num [point,form,Q.shear,normal]

theorem Vertex.chart_eq (v : Vertex) : diagram v = ofLaw (chart v.point) :=
  (chart_iff _ v.point_nonzero).mp v.point_has

def Vertex.table (v : Vertex) : Table H := lawCoordinates (chart v.point).val

theorem Vertex.represents (v : Vertex) : Encodes v.table (diagram v) := by
  rw [v.chart_eq]
  exact encodes_law _

theorem Vertex.move_point (σ : ℂ ≃+* ℂ) (v : Vertex) :
    (v.move σ).point = ⟨σ v.point.a,σ v.point.b,σ v.point.c,σ v.point.d,σ v.point.e⟩ := by
  cases v with
  | regular t =>
    cases t with
    | none => simp [map_ofNat,move,point,form,Q.regular,Q.shear,normal]
    | some t =>
      by_cases h : t = 0 <;> simp [move,point,Q.regular,h,normal]
  | _ => simp [map_ofNat,move,point,form,Q.shear,normal]

theorem Vertex.move_coeff (σ : ℂ ≃+* ℂ) (v : Vertex) :
    (v.move σ).point.coeff = σ ∘ v.point.coeff := by
  rw [move_point]
  funext i
  simp only [Q.coeff,Function.comp_apply]
  split_ifs <;> simp


section
open ScalarTail
variable (σ : ℂ ≃+* ℂ)

theorem twist_frame (i : Idx 4 4) : twist σ _ (frame i) = frame i := by
  rw [frame,Basis.reindex_apply,Pi.basisFun_apply]
  exact twist_basis σ _

theorem twist_word (c : Coeff) (p q : ℕ) :
    twist σ _ (W frame c p q) = W frame (σ ∘ c) p q :=
  twist_W σ (twist_frame σ) c p q

theorem conjugate_law (c : Coeff) :
    conjugate σ (law frame c) = law frame (σ ∘ c) :=
  conjugate_scalar σ (twist_frame σ) c

theorem Vertex.move_table (v : Vertex) :
    (v.move σ).table = σ ∘ v.table := by
  unfold table TerminalQuartic.chart
  simp only
  rw [move_coeff,← conjugate_law,coord_conjugate]

theorem twist_diagram (v : Vertex) :
    twistOrder σ H (diagram v) = diagram (v.move σ) := by
  have h := twist_encodes σ v.represents
  rw [← Vertex.move_table] at h
  exact h.unique (v.move σ).represents

theorem fixed_iff (v : Vertex) :
    twistOrder σ H (diagram v) = diagram v ↔ σ v.value = v.value := by
  rw [twist_diagram,diagram.injective.eq_iff,move_eq]

end

end FiniteHilbert.TerminalQuartic
