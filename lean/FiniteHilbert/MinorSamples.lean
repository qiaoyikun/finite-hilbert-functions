import FiniteHilbert.MinorCoordinates
import FiniteHilbert.MinorCovariance
import FiniteHilbert.MinorPolynomial

/-! Sample the full minor system at infinity and at k distinct affine points. -/
noncomputable section
open HilbertModality Module Matrix Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ}
variable {A : Projection n 2} {F : Forms 2} {t : Fin k → ℂ}

def probe (t : Fin k → ℂ) : Forms 2 →ₗ[ℂ] Vec (k+1) where
  toFun F := F ∘ Fin.cons (point 0 1) (fun i ↦ point 1 (t i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem probe_zero (ht : Function.Injective t) (h : F ∈ system A k)
    (hz : probe t F = 0) : F = 0 := by
  have hi : F (point 0 1) = 0 := congrFun hz 0
  have hf (i : Fin k) : F (point 1 (t i)) = 0 := by
    simpa [probe] using congrFun hz i.succ
  obtain ⟨p,hp⟩ := chart h
  have he : p = 0 := by
    by_contra hn
    have hd : p.natDegree < k := hp.degree.lt_of_ne fun eq ↦ by
      apply (leadingCoeff_ne_zero.mpr hn)
      rw [← coeff_natDegree,eq,hp.infinity,hi]
    exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero p ht
      (fun i ↦ (hp.affine _).trans (hf i)) (by rwa [Fintype.card_fin]))
  have hc (x y : ℂ) : F (point x y) = 0 := by
    by_cases hx : x = 0
    · have h0 : point x y = y • point 0 1 := by
        ext v; simp [point_apply,hx]
      rw [h0,hp.scale,hi,mul_zero]
    have h1 : point x y = x • point 1 (y/x) := by
      ext v
      simp [point_apply]
      field_simp
      exact mul_comm _ _
    rw [h1,hp.scale,← hp.affine,he,eval_zero,mul_zero]
  funext z
  rw [← point_eq z]
  exact hc _ _

theorem probe_inj (ht : Function.Injective t) (A : Projection n 2) :
    Function.Injective ((probe t).domRestrict (system A k)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro F h
  exact Subtype.ext (probe_zero ht F.property h)

theorem Complete.width_eq {r : ℕ} {J : Fin r → Fin k → Fin n}
    (hj : Complete J) (ht : Function.Injective t) (A : Projection n 2) :
    width A k = finrank ℂ (Submodule.span ℂ (Set.range (probe t ∘ coord A J))) := by
  have h := LinearMap.finrank_range_of_inj (probe_inj ht A)
  rw [LinearMap.range_domRestrict,hj.span,LinearMap.map_span,← Set.range_comp] at h
  rw [width,hj.span]
  exact h.symm

end FiniteHilbert.SymSq.Minors
