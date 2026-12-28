import FiniteHilbert.TransportKroneckerRelations

/-! The simultaneous orthogonal complement of the entries of the bounded relations. -/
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

def rowPerp (F : PairMap U) (p : ℕ) : Submodule ℂ U where
  carrier := {u | ∀ j ≤ p, ∀ x ∈ relations F j, ∀ i, F u (x i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb j hj x hx i
    rw [map_add,LinearMap.add_apply,ha j hj x hx i,hb j hj x hx i,add_zero]
  smul_mem' := by
    intro c a ha j hj x hx i
    rw [map_smul,LinearMap.smul_apply,ha j hj x hx i,smul_zero]

theorem perp_forward {e : U ≃ₗ[ℂ] V} (he : ∀ x y, F x y = G (e x) (e y)) {u : U}
    (hu : u ∈ rowPerp F p) : e u ∈ rowPerp G p := by
  intro j hj x hx i
  have hs (a b) : G a b = F (e.symm a) (e.symm b) := by
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  have h := hu j hj _ ((move_relations hs x).mp hx) i
  simpa only [he,e.apply_symm_apply] using h

theorem perp_iff {e : U ≃ₗ[ℂ] V} (he : ∀ x y, F x y = G (e x) (e y)) (u : U) :
    u ∈ rowPerp F p ↔ e u ∈ rowPerp G p := by
  refine ⟨perp_forward he,fun hu ↦ ?_⟩
  have hs (a b) : G a b = F (e.symm a) (e.symm b) := by
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  simpa only [e.symm_apply_apply] using perp_forward hs hu

theorem regular_perp (h : ¬ SingularPencil.Singular A) (p : ℕ) :
    rowPerp (tensor A) p = ⊤ := by
  refine eq_top_iff.mpr fun u _ j _ x hx i ↦ ?_
  rw [free_iff.mpr h j x hx.1 hx.2 i,map_zero]

end FiniteHilbert.Segre.Kronecker
