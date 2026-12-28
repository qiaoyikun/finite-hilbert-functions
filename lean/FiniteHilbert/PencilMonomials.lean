import FiniteHilbert.MonomialCoordinates
import FiniteHilbert.PencilRepresentatives
import FiniteHilbert.MonomialDimension

/-! Computing the dimensions of the two lowest monomial pencils. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module FiniteHilbert.SymSq
namespace FiniteHilbert.Pencils

variable {P : Pair} {p q : Sym2 (Fin 3)}

theorem Forms.unique {u v u' v' : T} (h : Forms u v P) (h' : Forms u' v' P) :
    u = u' ∧ v = v' := by
  constructor <;> apply quad_injective <;> apply QuadraticMap.ext <;> intro x
  · obtain ⟨w,rfl⟩ := coords.symm.surjective x
    exact congrArg Prod.fst ((h w).symm.trans (h' w))
  obtain ⟨w,rfl⟩ := coords.symm.surjective x
  exact congrArg Prod.snd ((h w).symm.trans (h' w))

theorem Relations.supported {A : Projection 3 4} (ha : Relations A P)
    (h : Forms (basis 3 p) (basis 3 q) P) : Supported (LinearMap.ker A) {p,q} := by
  obtain ⟨u,v,hk,hf⟩ := ha
  obtain ⟨rfl,rfl⟩ := hf.unique h
  rw [hk]
  exact supported_pair _ _

theorem Outputs.supported {A : Projection 3 2} (ha : Outputs A P)
    (h : Forms (basis 3 p) (basis 3 q) P) :
    Supported (LinearMap.ker A) ({p,q} : Finset _)ᶜ := by
  obtain ⟨c,hc,ec⟩ := monomial_form p
  obtain ⟨d,hd,ed⟩ := monomial_form q
  have he : two.toLinearMap.comp A =
      (c • (LinearMap.proj p : T →ₗ[ℂ] ℂ)).prod (d • (LinearMap.proj q : T →ₗ[ℂ] ℂ)) := by
    apply squares_ext
    intro x
    obtain ⟨w,rfl⟩ := coords.symm.surjective x
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,ha w,h w,ec,ed]
    rfl
  intro z
  rw [LinearMap.mem_ker,← two.map_eq_zero_iff,← LinearEquiv.coe_coe,
    ← LinearMap.comp_apply,he]
  change (c * z p,d * z q) = ((0,0) : ℂ × ℂ) ↔ _
  simp only [Finset.mem_compl,not_not,Finset.mem_insert,Finset.mem_singleton]
  simp [hc,hd,or_imp,forall_and]

theorem both_monomial {i : Fin 8} (h : Forms (basis 3 p) (basis 3 q) (shape i)) :
    Presentation.fiberDimension (outputDiagram (Fixed.pencils.enum i)) =
        (blocked ({p,q} : Finset _)).card ∧
      Presentation.fiberDimension (relationDiagram (Fixed.pencils.enum i)) =
        (blocked ({p,q} : Finset _)).card := by
  obtain ⟨A,ha,ho,hA⟩ := output_witness i
  obtain ⟨B,hb,hr,hB⟩ := relation_witness i
  exact ⟨(monomial_dim ha (ho.supported h) hA).trans (blocked_compl _),
    monomial_dim hb (hr.supported h) hB⟩

theorem lower_dimensions :
    let dims := fun (i : Fin 8) (d : ℕ) ↦
      Presentation.fiberDimension (outputDiagram (Fixed.pencils.enum i)) = d ∧
      Presentation.fiberDimension (relationDiagram (Fixed.pencils.enum i)) = d
    dims 5 4 ∧ dims 7 3 := by
  have h₇ : Forms (basis 3 s(0,1)) (basis 3 s(0,2)) (shape 5) := by
    rintro ⟨x,y,z⟩
    have h := xyz x y z
    simp only [Prod.mk.injEq] at h
    simp [shape,quad_basis,h.1,h.2.1,h.2.2,pow_two]
  have h₈ : Forms (basis 3 s(0,0)) (basis 3 s(0,1)) (shape 7) := by
    rintro ⟨x,y,z⟩
    have h := xyz x y z
    simp only [Prod.mk.injEq] at h
    simp [shape,quad_basis,h.1,h.2.1,h.2.2,pow_two]
  have h₄ : (blocked ({s(0,1),s(0,2)} : Finset (Sym2 (Fin 3)))).card = 4 := by decide
  have h₃ : (blocked ({s(0,0),s(0,1)} : Finset (Sym2 (Fin 3)))).card = 3 := by decide
  have e₇ := both_monomial h₇
  have e₈ := both_monomial h₈
  rw [h₄] at e₇
  rw [h₃] at e₈
  exact ⟨e₇,e₈⟩

end FiniteHilbert.Pencils
