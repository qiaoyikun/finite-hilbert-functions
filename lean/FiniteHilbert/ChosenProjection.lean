import FiniteHilbert.PresentationSpace
import HilbertModality.TruncationRanks
import HilbertModality.LawToIdeal
import HilbertModality.BinaryPair

/-!
# Presentations with prescribed generators

A surjection out of the truncation with the prescribed number of variables
is automatically minimal. Compare the full kernel rank and its intersection
with the square with those of one minimal presentation.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace FiniteHilbert.Presentation

variable {H : HF} {A : LocalModel} {f : Trunc H →ₐ[ℂ] A.carrier}

theorem minimal_projection (ha : HasHilbert A H) (hs : Function.Surjective f)
    (hm : Ideal.map f (plusIdeal H) = maximal A) :
    RingHom.ker f ≤ plusIdeal H ^ 2 := by
  refine late ha hs hm 2 ?_
  obtain ⟨g,hg,hk,hg'⟩ := ha.exists_trunc_projection
  have hw : LinearMap.ker g.toLinearMap ≤ power H 2 := hk
  have he := layers ha hg hg' 2
  rw [inf_eq_right.mpr hw] at he
  have hh := kernel_rank ha hg
  omega

theorem point_of_projection {a : Classes H} {π : Trunc H →ₐ[ℂ] a.out.val.carrier}
    (hs : Function.Surjective π) (hm : Ideal.map π (plusIdeal H) = maximal a.out.val) :
    ∃ b : Space H, b.J = RingHom.ker π ∧ classOf b = a := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  have he (i : ℕ) : (quotientPower H (RingHom.ker π) i).map e.toLinearMap =
      powerSpace a.out.val i := map_quotientPower_of_projection hs hm i
  have hy : RingHom.ker π ∈ Y H := by
    refine ⟨a.out.property.1,minimal_projection a.out.property hs hm,fun i _ _ ↦ ?_⟩
    rw [← a.out.property.power_rank,← he]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq
  exact ⟨⟨_,hy⟩,rfl,(classOf_eq (b := rep a)
    (presents_of_algEquiv hy (rep a).property (rep_models a) e (he 1))).trans (ofLaw_rep a)⟩


/-- Use a prescribed generating pair without moving it by any change
of variables. -/
theorem binary_projection {L : HF} {a : Classes (1::2::L)} {x y : a.out.val.carrier}
    (hg : Binary.Gen a.out.val x y) :
    ∃ (b : Space (1::2::L)) (π : Trunc (1::2::L) →ₐ[ℂ] a.out.val.carrier),
      b.J = RingHom.ker π ∧ classOf b = a ∧
      π (truncVar (1::2::L) (0 : Fin 2)) = x ∧ π (truncVar (1::2::L) (1 : Fin 2)) = y := by
  let g : Fin 2 → a.out.val.carrier := ![x,y]
  have hm (i) : g i ∈ maximal a.out.val := by
    fin_cases i
    · exact hg.left
    exact hg.right
  obtain ⟨π,hπ,hg'⟩ := exists_trunc_hom (H := 1::2::L)
    (maximal a.out.val) a.out.property.2.2.1 g hm
  have hs := hg.onto a.out.property.2.2.1 π ⟨_,hg' (0 : Fin 2)⟩ ⟨_,hg' (1 : Fin 2)⟩
  have he : Ideal.map π (plusIdeal (1::2::L)) = maximal a.out.val := by
    rw [← comap_maximal_trunc π hπ,Ideal.map_comap_of_surjective π hs]
  obtain ⟨b,hb,he'⟩ := point_of_projection (a := a) hs he
  exact ⟨b,π,hb,he',hg' (0 : Fin 2),hg' (1 : Fin 2)⟩

end FiniteHilbert.Presentation
