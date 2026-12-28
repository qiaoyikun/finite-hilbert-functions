import FiniteHilbert.RadicalFrame
import FiniteHilbert.ConjugateModel

/-!
# Projecting a fixed basis to the radical

The projection is independent of the chosen frame because the splitting
into scalar and radical parts is unique. In particular each automorphism
of a model over a given field preserves this projection semilinearly.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {A : LocalModel} {m : ℕ} {β : Law m} (F : RadicalFrame A β)

def radPart : A.carrier →ₗ[ℂ] powerSpace A 1 :=
  (F.f.comp F.coord).codRestrict _ fun x ↦ F.range ▸
    (show F.f (F.coord x) ∈ LinearMap.range F.f from ⟨_,rfl⟩)

theorem radPart_apply (x : A.carrier) : (radPart F x).val = F.f (F.coord x) := rfl

theorem radPart_onto : Function.Surjective (radPart F) := by
  intro x
  have hx : x.val ∈ LinearMap.range F.f := F.range.ge x.property
  obtain ⟨v,hv⟩ := hx
  refine ⟨F.f v,Subtype.ext ?_⟩
  rw [radPart_apply,F.coord_f,hv]

theorem radPart_fixed (e : A.carrier ≃ₛₗ[(σ : ℂ →+* ℂ)] A.carrier)
    (hm : ∀ a b, e (a*b) = e a * e b) {x : A.carrier} (hx : e x = x) :
    e (radPart F x).val = (radPart F x).val := by
  let E : A.carrier ≃+* A.carrier := ⟨e.toEquiv,hm,e.map_add⟩
  obtain ⟨c,u,rfl⟩ := F.decompose x
  rw [radPart_apply,F.coord_add]
  have hr : e (F.f u) ∈ maximal A := by
    change E (F.f u) ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp ((F.mem _).mp ⟨u,rfl⟩))
  obtain ⟨v,hv⟩ := (F.mem _).mpr hr
  have hs : e (algebraMap ℂ A.carrier c) = algebraMap ℂ A.carrier (σ c) := by
    rw [Algebra.algebraMap_eq_smul_one,LinearEquiv.map_smulₛₗ,show e 1 = 1 from E.map_one,
      Algebra.algebraMap_eq_smul_one]
    rfl
  rw [map_add,hs,← hv] at hx
  have he : (σ c,v) = (c,u) := F.split_injective hx
  exact hv.symm.trans (congrArg F.f (congrArg Prod.snd he))

end FiniteHilbert.Presentation
