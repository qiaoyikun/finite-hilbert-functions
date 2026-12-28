import FiniteHilbert.MinorMonomials

/-! Recover a homogeneous form on the line used for the ratio operator. -/
noncomputable section
open HilbertModality Module Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {k : ℕ} {F G : Forms 2}

def restrictLine : Forms 2 →ₗ[ℂ] (ℂ → ℂ) where
  toFun F z := F (point z (-1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Chart.eq_of_restrict {p q : ℂ[X]} (hp : Chart k F p) (hq : Chart k G q)
    (h : restrictLine F = restrictLine G) : F = G := by
  have he : p = q := by
    apply eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
    intro t ht
    have hn : t ≠ 0 := ht
    have hs : point 1 t = (-t) • point (-(t⁻¹)) (-1) := by
      ext v
      simp [point_apply,smul_eq_mul]
      field_simp
      ring
    have hh : F (point (-(t⁻¹)) (-1)) = G (point (-(t⁻¹)) (-1)) := congrFun h _
    change eval t p = eval t q
    rw [hp.affine,hq.affine,hs,hp.scale,hq.scale,hh]
  rw [hp.expand,hq.expand,he]

end FiniteHilbert.SymSq.Minors
