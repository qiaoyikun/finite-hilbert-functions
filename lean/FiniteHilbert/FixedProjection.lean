import FiniteHilbert.ProjectionDescent
import FiniteHilbert.DualClasses

/-! Normalizing the output basis upgrades an invariant kernel to a fixed projection. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.SymSq

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {n q : ℕ} {A : Projection n q} {a : Classes [1,n,q]} {k : Subfield ℂ}

def DefinedKernel (k : Subfield ℂ) (A : Projection n q) : Prop :=
  ∀ σ, Fixes k ∅ σ → ∀ z, twist σ _ z ∈ LinearMap.ker A ↔ z ∈ LinearMap.ker A

theorem fixed_kernel (hf : ∀ σ, Fixes k ∅ σ → twistProjection σ A = A) :
    DefinedKernel k A := by
  intro σ hσ z
  simpa only [hf σ hσ] using twist_ker σ A z

theorem normalized_columns (ha : law A ∈ orbit a) (h : DefinedKernel k A) :
    ∃ (B : Projection n q) (j : Fin q → Sym2 (Fin n)), law B ∈ orbit a ∧
      DefinedKernel k B ∧ ∀ i, B (basis n (j i)) = basisVector i := by
  have hs := surj_of_orbit ha
  have hv : Submodule.span ℂ (Set.range (A ∘ (basis n))) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,(basis n).span_eq,Submodule.map_top,
      LinearMap.range_eq_top.mpr hs]
  obtain ⟨j,b,hb⟩ := Presentation.select_basis _ hv (by simp [Vec] : finrank ℂ (Vec q) = q)
  let B := b.equivFun.toLinearMap.comp A
  have hk : LinearMap.ker B = LinearMap.ker A := by
    ext z
    simp [B]
  have hh : law B ∈ orbit a := by
    refine lawOrbit_trans ha (orbit_of_ker hs (b.equivFun.surjective.comp hs)
      (LinearEquiv.refl ℂ _) fun z ↦ ?_)
    change A z = 0 ↔ B (act _ z) = 0
    rw [← LinearMap.mem_ker,← LinearMap.mem_ker,hk]
    have he : act (LinearEquiv.refl ℂ (Vec n)) = LinearEquiv.refl ℂ _ := by
      apply LinearEquiv.toLinearMap_injective
      exact hom_ext (fun x y ↦ act_mul _ x y)
    rw [he]
    rfl
  refine ⟨B,j,hh,fun σ hσ z ↦ by rw [hk]; exact h σ hσ z,fun i ↦ ?_⟩
  change b.equivFun ((A ∘ (basis n)) (j i)) = _
  rw [← hb]
  funext l
  simp [basisVector,Pi.single_apply,Finsupp.single_apply,eq_comm]

theorem form_of_kernel (ha : law A ∈ orbit a) (h : DefinedKernel k A) : HasForm k a := by
  obtain ⟨B,j,hb,hk,hj⟩ := normalized_columns ha h
  apply form_of_projection hb
  intro σ hσ
  have he : LinearMap.ker (twistProjection σ B) = LinearMap.ker B := by
    ext z
    obtain ⟨z,rfl⟩ := (twist σ _).surjective z
    rw [twist_ker,hk σ hσ]
  obtain ⟨g,hg⟩ := change_output (surj_of_orbit hb)
    (surj_of_orbit (twistProjection_mem σ hb)) he.symm
  have hg' : g.toLinearMap = LinearMap.id := by
    apply (Pi.basisFun ℂ (Fin q)).ext
    intro i
    change g _ = Pi.basisFun ℂ (Fin q) i
    rw [← bv,← hj i,hg]
    exact (congrArg (twistProjection σ B) (twist_basis_sym σ (j i)).symm).trans
      ((twistProjection_apply σ B _).trans (by rw [hj,twist_basis]))
  refine LinearMap.ext fun z ↦ ?_
  rw [← hg]
  exact DFunLike.congr_fun hg' _

end FiniteHilbert.SymSq
