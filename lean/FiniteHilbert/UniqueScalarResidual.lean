import FiniteHilbert.ResidualChart

/-! A translation identifies all dependent regular residuals of the same size. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

theorem scalar_similar (a b : ℂ) (n : ℕ) :
    ProjectiveSimilarity (a • (1 : End ℂ (Vec n))) (b • (1 : End ℂ (Vec n))) := by
  refine ⟨LinearEquiv.refl ℂ _,1,0,b-a,1,by simp,fun x ↦ ?_⟩
  simp only [line_apply,LinearEquiv.refl_apply,one_smul,zero_smul,add_zero,
    LinearMap.smul_apply,Module.End.one_apply,sub_smul,sub_add_cancel]

theorem dependent_equivalent {B : Projection n 2}
    (ha : ¬ SingularPencil.Singular A) (hb : ¬ SingularPencil.Singular B)
    (h : ¬ Function.Surjective A) (g : ¬ Function.Surjective B) :
    Equivalent (tensor A) (tensor B) := by
  obtain ⟨A',h₁,he,a,ha'⟩ := scalar_chart ha h
  obtain ⟨B',h₂,ge,b,hb'⟩ := scalar_chart hb g
  refine he.trans (Equivalent.trans ?_ ge.symm)
  apply (RegularPencil.classification h₁ h₂ (tensor_symm A') (tensor_symm B')).mpr
  rw [ha',hb']
  exact scalar_similar a b n

theorem dependent_iff (ha : ¬ SingularPencil.Singular A) (h : ¬ Function.Surjective A) :
    Equivalent (tensor A) (tensor B) ↔
      n = m ∧ ¬ SingularPencil.Singular B ∧ ¬ Function.Surjective B := by
  constructor
  · exact fun he ↦ ⟨he.size,he.regular ha,mt he.symm.independent h⟩
  rintro ⟨rfl,hb,g⟩
  exact dependent_equivalent ha hb h g

end FiniteHilbert.Segre.Kronecker
