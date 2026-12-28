import FiniteHilbert.LinearLawRank

/-! Control a linear kernel along any polynomial curve of multiplication laws. -/
noncomputable section
open HilbertModality Module LinearMap Filter
namespace FiniteHilbert.Segre.Kronecker

variable {d : ℕ} {f : ℂ → Law d} {t : ℂ} {S : Set (Law d)}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem curve_avoids (hf : PolynomialCurve f) (hs : f t ∉ lawClosure S) :
    ∀ᶠ z in cofinite, f z ∉ S := by
  rw [mem_lawClosure] at hs
  push_neg at hs
  obtain ⟨p,hp,ht⟩ := hs
  obtain ⟨q,hq⟩ := eval_curve (fun z ↦ lawCoordinates (f z)) hf p
  have hn : q ≠ 0 := fun h ↦ ht (by rw [hq,h,Polynomial.eval_zero])
  have hh : ∀ᶠ z in cofinite, ¬q.IsRoot z := by
    rw [eventually_cofinite]
    simpa using Polynomial.finite_setOf_isRoot hn
  exact hh.mono fun z hz h ↦ hz ((hq z).symm.trans (mem_equations.mp hp _ h))

theorem generic_nullity (hf : PolynomialCurve f) (g : Law d →ₗ[ℂ] U →ₗ[ℂ] V) (t : ℂ) :
    ∀ᶠ z in cofinite, finrank ℂ (ker (g (f z))) ≤ finrank ℂ (ker (g (f t))) := by
  let k := finrank ℂ (ker (g (f t)))
  let T := {y | k < finrank ℂ (ker (g y))}
  have ho : f t ∉ lawClosure T := by
    intro h
    have he := (g (f t)).finrank_range_add_finrank_ker
    by_cases hk : k = finrank ℂ U
    · have ht : T = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
        (show k < finrank ℂ (ker (g y)) from hy).not_ge ((ker (g y)).finrank_le.trans hk.ge)
      rw [ht] at h
      have := mem_lawClosure.mp h 1 (mem_equations.mpr fun _ h ↦ False.elim h)
      simp at this
    have hl := closed_rank_bound g (b := finrank ℂ U - (k+1)) h fun y hy ↦ by
      have := (g y).finrank_range_add_finrank_ker
      change k < finrank ℂ (ker (g y)) at hy
      omega
    unfold k at *
    omega
  exact (curve_avoids hf ho).mono fun _ h ↦ le_of_not_gt h

end FiniteHilbert.Segre.Kronecker
