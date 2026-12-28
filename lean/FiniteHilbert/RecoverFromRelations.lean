import FiniteHilbert.OrthogonalSumRelations

/-! Transport a residual presentation and adjoin a summand vanishing on its relation complement. -/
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
variable {p : ℕ}

def Recovers (F : PairMap U) (G : PairMap V) (p : ℕ) :=
  ∃ (q : U →ₗ[ℂ] V) (s : V →ₗ[ℂ] U), (∀ v, s v ∈ rowPerp F p) ∧
    (∀ v, q (s v) = v) ∧
    ∀ x ∈ rowPerp F p, ∀ y ∈ rowPerp F p, F x y = G (q x) (q y)

theorem Recovers.transport (h : Recovers G D p) (he : Congruent F G) :
    Recovers F D p := by
  obtain ⟨e,he⟩ := he
  obtain ⟨q,s,hs,hq,hr⟩ := h
  refine ⟨q.comp e.toLinearMap,e.symm.toLinearMap.comp s,fun v ↦ ?_,fun v ↦ ?_,?_⟩
  · apply (perp_iff he _).mpr
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply] using hs v
  · simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply,hq]
  intro x hx y hy
  exact (he x y).trans (hr _ ((perp_iff he x).mp hx) _ ((perp_iff he y).mp hy))

theorem Recovers.adjoin (h : Recovers G D p)
    (hz : ∀ x ∈ rowPerp F p, ∀ y ∈ rowPerp F p, F x y = 0) :
    Recovers (orth F G) D p := by
  obtain ⟨q,s,hs,hq,hr⟩ := h
  refine ⟨q.comp (LinearMap.snd ℂ _ _),(0 : W →ₗ[ℂ] U).prod s,
    fun v ↦ (sum_perp _).mpr ⟨(rowPerp F p).zero_mem,hs v⟩,hq,?_⟩
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := (sum_perp _).mp hx
  obtain ⟨hy₁,hy₂⟩ := (sum_perp _).mp hy
  rw [orth_apply,hz _ hx₁ _ hy₁,zero_add]
  exact hr _ hx₂ _ hy₂

end FiniteHilbert.Segre.Kronecker
