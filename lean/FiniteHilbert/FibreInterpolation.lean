import FiniteHilbert.FibreEquation
import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation in a separating coordinate

The j-th entry is the unique polynomial of degree below the fibre
size with prescribed values at the roots. In particular the zero
polynomial works when the fibre is empty.
-/

noncomputable section
open Polynomial HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Codes

variable {κ : Type} [Fintype κ] {S : Set (κ → ℂ)} (h : S.Finite)

def interpolant (j : κ) : ℂ[X] :=
  Lagrange.interpolate h.toFinset (linear (first h)) (fun x ↦ x j)

theorem interpolant_iff (j : κ) (p : ℂ[X]) :
    p = interpolant h j ↔ p.degree < (S.ncard : WithBot ℕ) ∧
      ∀ x ∈ S, p.eval (linear (first h) x) = x j := by
  have hi : Set.InjOn (linear (first h)) (h.toFinset : Set (κ → ℂ)) := by
    simpa using first_injective h
  rw [interpolant,← Lagrange.eq_interpolate_iff _ hi,Set.ncard_eq_toFinset_card S h]
  simp only [Set.Finite.mem_toFinset]

theorem interpolant_degree (j : κ) :
    (interpolant h j).degree < (S.ncard : WithBot ℕ) :=
  ((interpolant_iff h j _).mp rfl).1

def recover (t : ℂ) (j : κ) := (interpolant h j).eval t

theorem recover_linear {x : κ → ℂ} (hx : x ∈ S) :
    recover h (linear (first h) x) = x :=
  funext fun j ↦ ((interpolant_iff h j _).mp rfl).2 x hx

theorem recover_root {t : ℂ} (ht : (equation h).eval t = 0) :
    recover h t ∈ S ∧ linear (first h) (recover h t) = t := by
  obtain ⟨x,hx,rfl⟩ := (equation_roots h t).mp ht
  rw [recover_linear h hx]
  exact ⟨hx,rfl⟩

def rootEquiv : {t : ℂ // (equation h).eval t = 0} ≃ S where
  toFun t := ⟨recover h t.val,(recover_root h t.property).1⟩
  invFun x := ⟨linear (first h) x.val,(equation_roots h _).mpr ⟨_,x.property,rfl⟩⟩
  left_inv t := Subtype.ext (recover_root h t.property).2
  right_inv x := Subtype.ext (recover_linear h x.property)

theorem interpolant_twist {ι : Type} {k : Subfield ℂ} {R : Fibers.Relation ι κ}
    (hs : Stable k ∅ (Fibers.graph R)) (hf : ∀ u, (R u).Finite)
    {σ : ℂ ≃+* ℂ} (hσ : Fixes k ∅ σ) (u : ι → ℂ) (j : κ) :
    (interpolant (hf u) j).map σ.toRingHom = interpolant (hf (σ ∘ u)) j := by
  rw [interpolant_iff]
  constructor
  · rw [Set.ncard_eq_toFinset_card _ (hf (σ ∘ u)),map_fibre hs hf hσ,Finset.card_map,
      ← Set.ncard_eq_toFinset_card _ (hf u)]
    exact degree_map_le.trans_lt (interpolant_degree _ _)
  intro x hx
  have hx' := (hf _).mem_toFinset.mpr hx
  rw [map_fibre hs hf hσ,Finset.mem_map] at hx'
  obtain ⟨y,hy,rfl⟩ := hx'
  change _ = σ (y j)
  rw [first_conjugate hs hf hσ]
  change eval (linear _ (σ ∘ y)) _ = _
  rw [linear_map,eval_map]
  refine (eval₂_at_apply σ.toRingHom (linear (first (hf u)) y)).trans ?_
  exact congrArg σ (congrFun (recover_linear (hf u) ((hf u).mem_toFinset.mp hy)) j)

end FiniteHilbert.Codes
