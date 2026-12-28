import FiniteHilbert.RadicalFrame
import HilbertModality.LiftingDerivations
import Mathlib.RingTheory.Artinian.Ring

/-!
# Derivations of the unital algebra

A complex derivation gives a dual-number section. By the companion's
stability lemma its second coordinate preserves the radical. Hence the
extension from radical coordinates is surjective as well as injective.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

variable {A : LocalModel} {d : ℕ} {b : Law d} {H : HF}

namespace RadicalFrame
open HilbertModality.Infinitesimal TrivSqZeroExt
variable (F : RadicalFrame A b)

def sectionHom (D : Derivation ℂ A.carrier A.carrier) : A.carrier →+* Thick A where
  toFun a := tau A a (D a)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    simp only [tau_snd,snd_mul,tau_fst,D.leibniz,smul_eq_mul,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,mul_comm y (D x)]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp

theorem preserves (D : Derivation ℂ A.carrier A.carrier) {a : A.carrier}
    (ha : a ∈ maximal A) : D a ∈ maximal A := by
  have hn : IsNilpotent (maximal A) := by
    rw [maximal,← IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨k,hk⟩ := hn
  have h : maximal A ^ (k+1) = ⊥ := by rw [pow_succ,hk,zero_mul,Ideal.zero_eq_bot]
  exact Lifts.stable (g := sectionHom D) (fun _ ↦ rfl) h a ha

theorem extension_surjective : Function.Surjective F.extension := by
  intro D
  let T := F.coord.comp (D.toLinearMap.comp F.f)
  have ht (u : Vec d) : F.f (T u) = D (F.f u) := by
    have h := preserves D ((F.mem _).mp ⟨u,rfl⟩)
    obtain ⟨v,hv⟩ := (F.mem _).mpr h
    change F.f (F.coord (D (F.f u))) = _
    rw [← hv,F.coord_f]
  have hm : T ∈ lawDerivations b := by
    refine (mem_lawDerivations b _).mpr fun u v ↦ F.inj ?_
    rw [ht,F.mul,D.leibniz,map_add,F.mul,F.mul,ht,ht,smul_eq_mul,smul_eq_mul]
    ring
  refine ⟨⟨T,hm⟩,Derivation.ext fun a ↦ ?_⟩
  obtain ⟨c,u,rfl⟩ := F.decompose a
  rw [map_add,map_add,Derivation.map_algebraMap,D.map_algebraMap,F.extension_f,ht]

def equivalence : lawDerivations b ≃ₗ[ℂ] Derivation ℂ A.carrier A.carrier :=
  LinearEquiv.ofBijective F.extension ⟨F.extension_injective,F.extension_surjective⟩

theorem restriction (D : Derivation ℂ A.carrier A.carrier) (v : Vec d) :
    F.f ((F.equivalence.symm D).val v) = D (F.f v) := by
  rw [← F.extension_f]
  exact congrArg (fun δ : Derivation ℂ A.carrier A.carrier ↦ δ (F.f v))
    (F.equivalence.apply_symm_apply D)

end RadicalFrame

theorem local_derivations (h : ModelsLaw A b) :
    derivationDim b = finrank ℂ (Derivation ℂ A.carrier A.carrier) := by
  obtain ⟨F⟩ := RadicalFrame.nonempty h
  exact F.equivalence.finrank_eq

theorem intrinsic_dimensions (h : HasHilbert A H) :
    let a : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A,h⟩
    let r := finrank ℂ (Derivation ℂ A.carrier A.carrier)
    orbitDimension a + r = (radicalDim H)^2 ∧
      Presentation.fiberDimension a + r = embDim H * radicalDim H := by
  let a : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A,h⟩
  obtain ⟨β,hβ,ha⟩ := h.exists_law
  have he : β ∈ orbit a := by
    apply (isomorphic_iff_lawOrbit (rep_models a) ha).mp
    exact Quotient.exact (Quotient.out_eq a)
  have hd := class_dimensions a β he
  rw [local_derivations ha] at hd
  exact hd

end FiniteHilbert
