import FiniteHilbert.RelationModel
import FiniteHilbert.SingleBinaryTwist

/-!
# Fields act on the complementary quartic by the same parameter
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Moduli FiniteHilbert.ScalarTail
namespace FiniteHilbert.TerminalQuartic.Relation

def locus {a : Classes H} {q : Q} (h : Has a.out.val q) (hn : q.a ≠ 0) : Locus K :=
  ⟨lawOf q.coeff,(law_models h hn).mem_X (pair.dual a).out.property⟩

theorem locus_eq {a : Classes H} {q : Q} (h : Has a.out.val q) (hn : q.a ≠ 0) :
    pair.dual a = ofLaw (locus h hn) :=
  (eq_ofLaw_iff _ _).mpr ((isomorphic_iff_lawOrbit (rep_models _) (law_models h hn)).mp
    ⟨AlgEquiv.refl⟩)

def table (v : Vertex) : Table K := lawCoordinates (lawOf v.point.coeff)

theorem represents (v : Vertex) : Encodes (table v) (diagram v) := by
  change Encodes _ (pair.dual (TerminalQuartic.diagram v))
  rw [locus_eq v.point_has v.point_nonzero]
  exact encodes_law (locus v.point_has v.point_nonzero)

variable (σ : ℂ ≃+* ℂ)

theorem twist_basis' (i : SingleBinary.Index 4) : twist σ _ (basis i) = basis i := by
  rw [basis,Basis.reindex_apply,Pi.basisFun_apply]
  exact twist_basis σ _

theorem move_replacement (c : Coeff) :
    twist σ _ (replacement c) = replacement (σ ∘ c) := by
  simp only [replacement,map_add,LinearEquiv.map_smulₛₗ,twist_basis',Function.comp_apply]
  simp [map_ofNat]

theorem conjugate_law (c : Coeff) : conjugate σ (lawOf c) = lawOf (σ ∘ c) := by
  rw [lawOf,lawOf,SingleBinary.conjugate_product σ (twist_basis' σ),move_replacement]

theorem move_table (v : Vertex) : table (v.move σ) = σ ∘ table v := by
  rw [table,table,Vertex.move_coeff,← conjugate_law,coord_conjugate]

theorem twist_diagram (v : Vertex) :
    twistOrder σ K (diagram v) = diagram (v.move σ) := by
  have h := twist_encodes σ (represents v)
  rw [← move_table] at h
  exact h.unique (represents _)

theorem fixed_iff (v : Vertex) :
    twistOrder σ K (diagram v) = diagram v ↔ σ v.value = v.value := by
  rw [twist_diagram,diagram.injective.eq_iff,Vertex.move_eq]

end FiniteHilbert.TerminalQuartic.Relation
