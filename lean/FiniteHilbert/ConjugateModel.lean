import FiniteHilbert.ConjugateLaw
import HilbertModality.Isomorphism

/-!
# From automorphisms of an unmarked algebra to conjugate radical laws

The full algebra may be presented on a basis that does not contain the
unit or a basis of the radical. A field automorphism fixing its structure
constants acts semilinearly. Nonunits give an intrinsic description of
the radical and hence the conjugate law belongs to the original orbit.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {ι : Type} {d : ℕ} (σ : ℂ ≃+* ℂ)

section Full

variable [Fintype ι] {A : Type} [CommRing A] [Algebra ℂ A] (B : Basis ι ℂ A)

def twistOn : A ≃ₛₗ[(σ : ℂ →+* ℂ)] A :=
  (B.equivFun.trans (twist σ ι)).trans B.equivFun.symm

theorem twistOn_basis (i : ι) : twistOn σ B (B i) = B i := by
  classical
  apply B.equivFun.injective
  simp only [twistOn,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  funext j
  rw [twist_apply,B.equivFun_self]
  split <;> simp

theorem twistOn_mul (t : ι → ι → ι → ℂ)
    (hb : ∀ i j, B i * B j = ∑ l, t i j l • B l)
    (ht : ∀ i j l, σ (t i j l) = t i j l) :
    ∀ u v, twistOn σ B (u * v) = twistOn σ B u * twistOn σ B v := by
  have h (i j) : twistOn σ B (B i * B j) = twistOn σ B (B i) * twistOn σ B (B j) := by
    rw [twistOn_basis,twistOn_basis,hb]
    simp only [map_sum,LinearEquiv.map_smulₛₗ,twistOn_basis]
    exact Finset.sum_congr rfl fun l _ ↦ congrArg (· • B l) (ht i j l)
  intro u v
  rw [← B.sum_repr u,← B.sum_repr v]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,
    LinearEquiv.map_smulₛₗ,h]

end Full

theorem conjugate_models {A : LocalModel} {β : Law d} (hm : ModelsLaw A β)
    (e : A.carrier ≃ₛₗ[(σ : ℂ →+* ℂ)] A.carrier)
    (he : ∀ u v, e (u * v) = e u * e v) :
    ModelsLaw A (conjugate σ β) := by
  obtain ⟨f,hi,hr,hf⟩ := hm
  let g : Vec d →ₗ[ℂ] A.carrier :=
    e.toLinearMap.comp (f.comp (twist σ (Fin d)).symm.toLinearMap)
  have hg (x) : g (twist σ _ x) = e (f x) := by
    simp only [g,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  refine ⟨g,e.injective.comp (hi.comp (twist σ _).symm.injective),?_,?_⟩
  · let E : A.carrier ≃+* A.carrier := ⟨e.toEquiv,he,e.map_add⟩
    have hp (x : A.carrier) : e x ∈ powerSpace A 1 ↔ x ∈ powerSpace A 1 := by
      rw [powerSpace,pow_one]
      change E x ∈ IsLocalRing.maximalIdeal _ ↔ x ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
        mem_nonunits_iff,isUnit_map_iff]
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [hp,← hr,LinearMap.mem_range,LinearMap.mem_range]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨z,rfl⟩ := (twist σ _).surjective v
      exact ⟨z,e.injective ((hg z).symm.trans hv)⟩
    rintro ⟨z,rfl⟩
    exact ⟨_,hg z⟩
  intro x y
  obtain ⟨u,rfl⟩ := (twist σ _).surjective x
  obtain ⟨v,rfl⟩ := (twist σ _).surjective y
  rw [conjugate_mul,hg,hg,hg,hf,he]

theorem orbit_of_fixed_table {A : LocalModel} {β : Law d} (hm : ModelsLaw A β)
    [Fintype ι] (B : Basis ι ℂ A.carrier) (t : ι → ι → ι → ℂ)
    (hb : ∀ i j, B i * B j = ∑ l, t i j l • B l)
    (ht : ∀ i j l, σ (t i j l) = t i j l) :
    conjugate σ β ∈ lawOrbit β :=
  (isomorphic_iff_lawOrbit hm (conjugate_models σ hm _ (twistOn_mul σ B t hb ht))).mp
    ⟨AlgEquiv.refl⟩

end FiniteHilbert.Parameters
