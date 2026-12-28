import FiniteHilbert.TwistedPencilEvaluation
import FiniteHilbert.PencilDeterminants
import FiniteHilbert.MarkedArithmetic

/-! The determinant tuple and the regular locus commute with field automorphisms. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.Parameters FiniteHilbert.SymSq FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Determinants

variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x : Classes [1,n,2]} {u : Vec n}
variable (σ : ℂ ≃+* ℂ)

theorem twisted_roots (hx : Represents L x) (hu : Roots L u) :
    ∃ M, Represents M (twistOrder σ _ x) ∧ Roots M (σ ∘ u) := by
  obtain ⟨A,ha,ho,hr⟩ := hx
  have hj : leading n (law (twistProjection σ A)) ≠ 0 := by
    rw [twisted_leading]
    exact (map_ne_zero σ).mpr (leading_iff.mpr ha)
  let h := leading_iff.mp hj
  obtain ⟨M,hm⟩ := record (op h)
  refine ⟨M,⟨_,h,twistProjection_mem σ ho,hm⟩,fun r s ↦ ?_⟩
  obtain ⟨r,rfl⟩ := σ.surjective r
  obtain ⟨s,rfl⟩ := σ.surjective s
  apply mul_left_cancel₀ hj
  rw [← evaluation h hm,twisted_det,twisted_leading,evaluation ha hr,hu]
  simp only [map_mul,map_prod,map_add,Function.comp_apply]

theorem twisted_regular (hx : x ∉ SingularPencil.locus n) :
    twistOrder σ _ x ∉ SingularPencil.locus n := by
  obtain ⟨L,hL⟩ := (Segre.regular_iff _).mp hx
  obtain ⟨u,hu⟩ := hL.roots
  obtain ⟨_,h,_⟩ := twisted_roots σ hL hu
  exact h.regular

variable {D : BinaryForms.Diagram H n} (hD : BinaryForms.Marked.Equivariant D) (hn : 2 ≤ n)

include hD in
theorem twisted_map (a : RegularClasses n) :
    detMap D hn ⟨_,twisted_regular σ a.property⟩ = twistOrder σ _ (detMap D hn a) := by
  obtain ⟨_,_,hx,hu⟩ := has_roots a
  obtain ⟨_,hy,hv⟩ := twisted_roots σ hx hu
  exact (detMap_apply D hn (x := ⟨_,twisted_regular σ a.property⟩) hy hv).trans
    ((hD σ _).symm.trans (congrArg (twistOrder σ _) (detMap_apply D hn (x := a) hx hu).symm))

end FiniteHilbert.Segre.Determinants
