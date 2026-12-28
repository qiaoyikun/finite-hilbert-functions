import FiniteHilbert.CodeGraph
import FiniteHilbert.HasseRelation

/-!
# The order and the Hasse graph on coefficient tuples
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H}
variable {K : HF} {R : Classes H → Classes K → Prop}

def pairCodes (R : Classes H → Classes K → Prop) (x : Coordinates H) : Set (Coordinates K) :=
  {y | ∃ a b, x = code a ∧ y = code b ∧ R a b}

theorem pairCodes_iff (R : Classes H → Classes K → Prop) (a : Classes H) (b : Classes K) :
    code b ∈ pairCodes R (code a) ↔ R a b := by
  refine ⟨?_,fun h ↦ ⟨a,b,rfl,rfl,h⟩⟩
  rintro ⟨c,d,hc,hd,h⟩
  rwa [code_injective hc,code_injective hd]

theorem pairCodes_graph (R : Classes H → Classes K → Prop) :
    Fibers.graph (pairCodes R) =
      parallel (tableCode _) (tableCode _) '' Fibers.graph (pairLaws R) := by
  ext y
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨Sum.elim (lawCoordinates (rep a).val) (lawCoordinates (rep b).val),
      ⟨a,b,encodes_rep a,encodes_rep b,h⟩,?_⟩
    funext i
    cases i with
    | inl i => exact congrFun ((tableCode_eq (encodes_rep a)).trans ha.symm) i
    | inr i => exact congrFun ((tableCode_eq (encodes_rep b)).trans hb.symm) i
  rintro ⟨z,⟨a,b,ha,hb,h⟩,rfl⟩
  exact ⟨a,b,tableCode_eq ha,tableCode_eq hb,h⟩

theorem code_relation_iff :
    ConstructibleSet (Fibers.graph (pairCodes R)) ↔ ConstructibleRel R := by
  have hg := (tableCode_graph (radicalDim H)).prod (tableCode_graph (radicalDim K))
  constructor
  · intro h
    apply of_affine (P := fun x y ↦ tableCode _ y ∈ pairCodes R (tableCode _ x))
    · exact hg.preimage h
    intro u v
    rw [tableCode_eq (encodes_law u),tableCode_eq (encodes_law v),pairCodes_iff]
  intro h
  rw [pairCodes_graph]
  exact hg.image h

theorem code_order (H : HF) :
    ConstructibleSet (Fibers.graph (pairCodes fun a b : Classes H ↦ b ≤ a)) :=
  code_relation_iff.mpr (specialization_graph H)

theorem code_hasse (H : HF) :
    ConstructibleSet (Fibers.graph (pairCodes (Arrow (P := Classes H)))) :=
  code_relation_iff.mpr (hasse_graph H)

end FiniteHilbert.Parameters
