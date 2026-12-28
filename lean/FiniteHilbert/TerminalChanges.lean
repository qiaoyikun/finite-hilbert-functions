import FiniteHilbert.TerminalEvaluation

/-!
# Only the linear part acts on the last power

Invertibility of this linear part can be read directly on pure powers.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace FiniteHilbert.Terminal

theorem power_difference {A : Type*} [CommRing A] {I : Ideal A}
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (he : x-y ∈ I^2) (d : ℕ) :
    x^d-y^d ∈ I^(d+1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring]
    apply Ideal.add_mem
    · rw [pow_succ]
      exact Ideal.mul_mem_mul ih hx
    rw [show n+1+1 = n+2 by omega,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hy n) he

variable {H : HF}

abbrev Move (H : HF) := Trunc H ≃ₐ[ℂ] Trunc H
abbrev Change (H : HF) := Vec (embDim H) ≃ₗ[ℂ] Vec (embDim H)

def action (f : Move H) : W H ≃ₗ[ℂ] W H :=
  f.toLinearEquiv.ofSubmodules _ _ (carries_power f (lastDegree H))

theorem action_val (f : Move H) (z : W H) : (action f z).val = f z.val := rfl

def Acts (f : Move H) (g : Change H) : Prop :=
  ∀ x, action f (purePower H x) = purePower H (g x)

theorem realize (g : Change H) : ∃ f : Move H, Acts f g := by
  obtain ⟨f,_,hf⟩ := linear_move (H := H) g
  obtain ⟨b,_,hb⟩ := linear_move (H := H) g.symm
  have h₁ : f.comp b = AlgHom.id ℂ _ := by
    apply PlaneCubic.ext
    intro x
    rw [AlgHom.comp_apply,hb,hf,g.apply_symm_apply,AlgHom.id_apply]
  have h₂ : b.comp f = AlgHom.id ℂ _ := by
    apply PlaneCubic.ext
    intro x
    rw [AlgHom.comp_apply,hf,hb,g.symm_apply_apply,AlgHom.id_apply]
  refine ⟨AlgEquiv.ofAlgHom f b h₁ h₂,fun x ↦ Subtype.ext ?_⟩
  change f (lin H x ^ lastDegree H) = lin H (g x) ^ lastDegree H
  rw [map_pow,hf]

theorem power_zero {x : Vec (embDim H)} (hx : purePower H x = 0) : x = 0 := by
  funext i
  have h := sample_power (H := H) x (basisVector i)
  rw [hx,map_zero,SymSq.dual_symm,SymSq.dual_basis] at h
  exact by_contra fun hn ↦ pow_ne_zero (lastDegree H) hn h.symm

theorem first_order (f : Move H) : ∃ g : Vec (embDim H) →ₗ[ℂ] Vec (embDim H),
    ∀ x, f (lin H x) - lin H (g x) ∈ power H 2 := by
  have hv (i) : ∃ y, f (lin H (basisVector i)) - lin H y ∈ power H 2 := by
    obtain ⟨_,⟨y,rfl⟩,he⟩ := exists_linear_part (T := LinearMap.range (lin H))
      (fun j ↦ ⟨_,lin_basis j⟩) _ (carries_plus f (lin_mem (basisVector i)))
    exact ⟨y,he⟩
  choose y hy using hv
  let g := (Pi.basisFun ℂ _).constr ℂ y
  have hg (i) : g (basisVector i) = y i := by
    rw [show basisVector i = Pi.basisFun ℂ _ i from (Pi.basisFun_apply _ _ _).symm]
    exact Basis.constr_basis _ _ _ _
  refine ⟨g,fun x ↦ ?_⟩
  rw [← expand x]
  simp only [map_sum,map_smul,hg,← Finset.sum_sub_distrib,← smul_sub]
  exact (power H 2).sum_mem fun i _ ↦ (power H 2).smul_mem _ (hy i)


theorem linear_part (hd : 0 < lastDegree H) (f : Move H) : ∃ g : Change H, Acts f g := by
  obtain ⟨g,hg⟩ := first_order f
  have hf (x) : action f (purePower H x) = purePower H (g x) := by
    apply Subtype.ext
    rw [action_val]
    change f (lin H x ^ lastDegree H) = lin H (g x) ^ lastDegree H
    rw [map_pow]
    have he := power_difference (carries_plus f (lin_mem x)) (lin_mem (g x)) (hg x)
      (lastDegree H)
    rwa [plusIdeal_nilpotent,Ideal.mem_bot,sub_eq_zero] at he
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply power_zero
    apply (action f).injective
    rw [hf,hx]
    apply Subtype.ext
    rw [action_val]
    change lin H 0 ^ lastDegree H = f 0
    rw [map_zero,map_zero,zero_pow hd.ne']
  exact ⟨LinearEquiv.ofInjectiveEndo g hi,hf⟩

end FiniteHilbert.Terminal
