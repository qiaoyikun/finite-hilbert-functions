import FiniteHilbert.DerivationDimension
import HilbertModality.LawToIdeal
import Mathlib.RingTheory.Derivation.Basic

/-!
# Extending derivations of a radical law

We use a choice of radical coordinates exactly as in ModelsLaw. The
extension is zero on scalars and agrees with the given map on the radical.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

structure RadicalFrame (A : LocalModel) {d : ℕ} (b : Law d) where
  f : Vec d →ₗ[ℂ] A.carrier
  inj : Function.Injective f
  range : LinearMap.range f = powerSpace A 1
  mul : ∀ u v, f (b u v) = f u * f v

namespace RadicalFrame
variable {A : LocalModel} {d : ℕ} {b : Law d} (F : RadicalFrame A b)
local notation "ι" => algebraMap ℂ A.carrier

theorem nonempty (h : ModelsLaw A b) : Nonempty (RadicalFrame A b) := by
  obtain ⟨f,hi,hr,hf⟩ := h
  exact ⟨f,hi,hr,hf⟩

theorem mem (a : A.carrier) : a ∈ LinearMap.range F.f ↔ a ∈ maximal A := by
  rw [F.range,powerSpace,pow_one]
  rfl

theorem split_surjective : Function.Surjective ((Algebra.linearMap ℂ A.carrier).coprod F.f) := by
  intro a
  obtain ⟨c,hc⟩ := A.sub_scalar_mem a
  obtain ⟨u,hu⟩ := (F.mem _).mpr hc
  refine ⟨(c,u),?_⟩
  change ι c + F.f u = a
  rw [hu,add_sub_cancel]

theorem split_injective : Function.Injective ((Algebra.linearMap ℂ A.carrier).coprod F.f) := by
  rintro ⟨a,u⟩ ⟨c,v⟩ h
  change ι a + F.f u = ι c + F.f v at h
  have hf (x : Vec d) : IsLocalRing.residue A.carrier (F.f x) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((F.mem _).mp ⟨x,rfl⟩)
  have he := congrArg (IsLocalRing.residue A.carrier) h
  rw [map_add,map_add,hf,hf,add_zero,add_zero] at he
  have : a = c := A.residue.injective he
  subst c
  exact Prod.ext rfl (F.inj (add_left_cancel h))

def split : (ℂ × Vec d) ≃ₗ[ℂ] A.carrier :=
  LinearEquiv.ofBijective _ ⟨F.split_injective,F.split_surjective⟩

def coord : A.carrier →ₗ[ℂ] Vec d := (LinearMap.snd ℂ ℂ _).comp F.split.symm.toLinearMap

theorem coord_add (c : ℂ) (x : Vec d) : F.coord (ι c + F.f x) = x :=
  congrArg Prod.snd (F.split.symm_apply_apply (c,x))

theorem coord_f (x : Vec d) : F.coord (F.f x) = x := by
  simpa using F.coord_add 0 x

theorem decompose (a : A.carrier) : ∃ c u, a = ι c + F.f u := by
  obtain ⟨⟨c,u⟩,e⟩ := F.split_surjective a
  exact ⟨c,u,e.symm⟩

theorem coord_mul (c e : ℂ) (u v : Vec d) :
    F.coord ((ι c + F.f u) * (ι e + F.f v)) = c • v + e • u + b u v := by
  have h : (ι c + F.f u) * (ι e + F.f v) = ι (c*e) + F.f (c • v + e • u + b u v) := by
    rw [map_add,map_add,map_smul,map_smul,F.mul,map_mul,Algebra.smul_def,Algebra.smul_def]
    ring
  rw [h,F.coord_add]

def prolong (T : lawDerivations b) : Derivation ℂ A.carrier A.carrier :=
  Derivation.mk' (F.f.comp (T.val.comp F.coord)) (by
    intro x y
    obtain ⟨c,u,rfl⟩ := F.decompose x
    obtain ⟨e,v,rfl⟩ := F.decompose y
    have ht := (mem_lawDerivations b _).mp T.property
    simp only [LinearMap.comp_apply,F.coord_mul,F.coord_add]
    simp only [map_add,map_smul,ht,F.mul]
    simp only [smul_eq_mul,Algebra.smul_def]
    ring)

theorem prolong_apply (T : lawDerivations b) (a : A.carrier) :
    F.prolong T a = F.f (T.val (F.coord a)) := rfl

def extension : lawDerivations b →ₗ[ℂ] Derivation ℂ A.carrier A.carrier where
  toFun := F.prolong
  map_add' T U := by
    refine Derivation.ext fun a ↦ ?_
    simp [prolong_apply]
  map_smul' c T := by
    refine Derivation.ext fun a ↦ ?_
    simp [prolong_apply]

theorem extension_f (T : lawDerivations b) (v : Vec d) :
    F.extension T (F.f v) = F.f (T.val v) := by
  change F.prolong T (F.f v) = _
  rw [prolong_apply,F.coord_f]

theorem extension_injective : Function.Injective F.extension := by
  intro T U he
  apply Subtype.ext
  refine LinearMap.ext fun v ↦ F.inj ?_
  rw [← F.extension_f,he,F.extension_f]

end RadicalFrame
end FiniteHilbert
