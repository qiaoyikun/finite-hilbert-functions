import FiniteHilbert.MonomialBlocks
import FiniteHilbert.StabilizerEquality
import FiniteHilbert.TerminalLine

/-!
# The presentation dimension for every monomial relation plane

This includes the single-relation formula m(n-1) for support size m.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ} {a : Space H} {A : LocalModel}

def equationSpace (a : Space H) : Submodule ℂ (Poly (embDim H)) :=
  (relations a).map (homogeneousSubmodule (Fin (embDim H)) ℂ (lastDegree H)).subtype

theorem equations_iff (h : Shape H r) (T : Square (embDim H)) :
    T ∈ stabilizer a ↔
    ∀ p ∈ equationSpace a, fieldMap _ T p ∈ equationSpace a := by
  constructor
  · rintro ht _ ⟨f,hf,rfl⟩
    obtain ⟨g,hg⟩ := invariant h ht ⟨f,hf⟩
    exact ⟨_,g.property,hg.symm⟩
  intro ht f
  obtain ⟨g,hg,he⟩ := ht _ ⟨_,f.property,rfl⟩
  change g.val = fieldMap _ T f.val.val at he
  rw [← he]
  exact (relation_mem _ _).mp hg

variable {D : Finset (Exponent (embDim H))}

theorem monomial_stabilizer (h : Shape H r) (he : equationSpace a = monomials D) :
    stabilizer a = LinearMap.ker (readBlocks D) := by
  ext T
  rw [equations_iff h,he,blocks_iff,LinearMap.mem_ker]
  constructor
  · intro h
    exact funext fun ij ↦ h ij.val ij.property
  intro e ij hij
  exact congrFun e ⟨ij,hij⟩

theorem monomial_dimension (h : Shape H r) (he : equationSpace a = monomials D) :
    fiberDimension (classOf a) = (blocks D).card := by
  have hd := stabilizer_dimension h (a := a) rfl
  rw [monomial_stabilizer h he] at hd
  exact Nat.add_right_cancel (hd.trans (blocks_rank D).symm)

theorem equation_line (h : Shape H 1) (p : Forms (embDim H) (lastDegree H))
    (hp : homogeneousEquiv H p ≠ 0) :
    equationSpace (h.line hp) = Submodule.span ℂ {p.val} := by
  rw [equationSpace,relations,h.plane_line,Submodule.map_span,Set.image_singleton]
  simp only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [Submodule.map_span,Set.image_singleton]
  rfl

theorem single_monomial (h : Shape H 1) (m : Exponent (embDim H))
    (p : Forms (embDim H) (lastDegree H)) (hm : p.val = unitMon m)
    (hp : homogeneousEquiv H p ≠ 0) :
    fiberDimension (h.point hp) = m.support.card * (embDim H-1) := by
  rw [← blocks_singleton]
  apply monomial_dimension h
  rw [equation_line,hm,monomials,Finset.coe_singleton,Set.image_singleton]

theorem one_relation (h : Shape H 1) {z : W H} (hz : z ≠ 0)
    (m : Exponent (embDim H)) (hm : ((homogeneousEquiv H).symm z).val = unitMon m) :
    fiberDimension (h.point hz) = m.support.card * (embDim H-1) := by
  have he := single_monomial h m _ hm (by simpa using hz)
  simpa only [LinearEquiv.apply_symm_apply] using he

theorem unit_letter {n : ℕ} (i : Fin n) :
    linearForm (basisVector i) = MvPolynomial.X i := by
  simp [linearForm,basisVector,Pi.single_apply]

theorem support_sum {n : ℕ} (m w : Exponent n) :
    (m+w).support = m.support ∪ w.support := by
  ext i
  simp [Finsupp.mem_support_iff]
  tauto

end FiniteHilbert.Terminal.Flow
