import FiniteHilbert.SignedDiagram
import FiniteHilbert.ConjugateOrder

/-!
# A chart for every label, compatible with field automorphisms
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

open Parameters Moduli

def Vertex.move (σ : ℂ ≃+* ℂ) : Vertex → Vertex
  | regular t => regular (t.map σ)
  | v => v

theorem Vertex.move_eq (v : Vertex) (σ : ℂ ≃+* ℂ) :
    v.move σ = v ↔ σ v.value = v.value := by
  rcases v with _|_|_|_|(_|t) <;> simp [move,value]

def Point.act (σ : ℂ ≃+* ℂ) (p : Point) : Point :=
  ⟨⟨σ p.form.a,σ p.form.b,σ p.form.c,σ p.form.d,σ p.form.e⟩,σ p.sign⟩

def Vertex.start (v : Vertex) : Point :=
  if v.point.form.a = 0 then v.point.shear 1 else v.point

theorem Vertex.start_has (v : Vertex) : Has (diagram v).out.val v.start := by
  unfold start
  split
  · exact v.has.moves (.shear _ _)
  exact v.has

theorem Vertex.first (v : Vertex) : v.start.form.a ≠ 0 := by
  unfold start
  split
  · rename_i h
    rcases v with _|_|_|_|(_|s) <;> norm_num [point,Point.shear,Q.shear] at h ⊢
    norm_num [h]
  exact ‹_›

theorem Vertex.chart_eq (v : Vertex) : diagram v = ofLaw (chart v.start) :=
  (chart_iff _ (v.start_has.valid (diagram v).out.property) v.first).mp v.start_has

variable (σ : ℂ ≃+* ℂ)

theorem Vertex.move_point (v : Vertex) : (v.move σ).point = v.point.act σ := by
  rcases v with _|_|_|_|(_|t) <;> simp [move,point,Point.act,map_ofNat]

theorem Vertex.move_start (v : Vertex) : (v.move σ).start.unit = v.start.unit.act σ := by
  simp only [start,move_point,Point.act,map_eq_zero]
  split <;> ext <;> simp [Point.unit,Point.shear,Q.shear,Point.act,map_ofNat]

theorem twist_B (i : Fin 7) : twist σ _ (B i) = B i := by
  rw [B,Pi.basisFun_apply]
  exact twist_basis σ _

theorem twist_word (p : Point) (i j : ℕ) :
    twist σ _ (word p i j) = word (p.act σ) i j := by
  unfold word
  split <;> simp only [map_add,LinearEquiv.map_smulₛₗ,twist_B,Point.act,map_zero,
    map_neg,map_sub,map_mul,map_ofNat]
  all_goals rfl

theorem conjugate_law (p : Point) :
    conjugate σ (law p) = law (p.act σ) := by
  refine B.ext fun i ↦ B.ext fun j ↦ ?_
  have ht := conjugate_mul σ (law p) (B i) (B j)
  rw [twist_B,twist_B,law_basis,twist_word] at ht
  exact ht.trans (law_basis _ _ _).symm

def Vertex.table (v : Vertex) : Table H := lawCoordinates (chart v.start).val

theorem Vertex.represents (v : Vertex) : Encodes v.table (diagram v) := by
  rw [v.chart_eq]
  exact encodes_law _

theorem Vertex.move_table (v : Vertex) : (v.move σ).table = σ ∘ v.table := by
  unfold table chart
  simp only
  rw [move_start,← conjugate_law,coord_conjugate]

theorem twist_diagram (v : Vertex) :
    twistOrder σ H (diagram v) = diagram (v.move σ) := by
  have h := twist_encodes σ v.represents
  rw [← Vertex.move_table] at h
  exact h.unique (v.move σ).represents

theorem fixed_iff (v : Vertex) :
    twistOrder σ H (diagram v) = diagram v ↔ σ v.value = v.value := by
  rw [twist_diagram,diagram.injective.eq_iff,v.move_eq]

end FiniteHilbert.BinaryPencil
