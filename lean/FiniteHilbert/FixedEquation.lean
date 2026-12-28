import FiniteHilbert.PrimitiveTableValue

/-! A polynomial and recovery formulas over a field preserving a finite set. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.Codes

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {s : Finset (ι → ℂ)}

theorem fixed_eqn (h : ∀ σ : ℂ ≃+* ℂ, Fixes k ∅ σ → s.map (mapVector σ.toRingHom) = s) :
    equation s.finite_toSet ∈ Polynomial.lifts k.subtype ∧
      ∀ i, interpolant s.finite_toSet i ∈ Polynomial.lifts k.subtype := by
  have over (p : ℂ[X]) (hp : ∀ σ : ℂ ≃+* ℂ, Fixes k ∅ σ → p.map σ.toRingHom = p) :
      p ∈ Polynomial.lifts k.subtype := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    refine ⟨⟨_,fixed_iff_mem.mp ?_⟩,rfl⟩
    intro σ hs
    exact (coeff_map σ.toRingHom n).symm.trans (congrArg (fun q : ℂ[X] ↦ q.coeff n) (hp σ hs))
  constructor
  · apply over
    intro σ hs
    rw [equation,Polynomial.map_prod,show s.finite_toSet.toFinset = s by ext; simp]
    conv_rhs => arg 1; rw [← h σ hs]
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro y _
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact congrArg (fun t ↦ Polynomial.X - C t) (linear_map _ σ y).symm
  intro i
  apply over
  intro σ hs
  rw [interpolant_iff]
  refine ⟨degree_map_le.trans_lt (interpolant_degree _ _),?_⟩
  intro x hx
  have hx' : x ∈ s.map (mapVector σ.toRingHom) := by rw [h σ hs]; exact hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx'
  change eval (linear _ (σ ∘ y)) _ = σ (y i)
  rw [linear_map,eval_map]
  refine (eval₂_at_apply σ.toRingHom (linear (first s.finite_toSet) y)).trans ?_
  exact congrArg σ (congrFun (recover_linear s.finite_toSet hy) i)

end FiniteHilbert.Codes
