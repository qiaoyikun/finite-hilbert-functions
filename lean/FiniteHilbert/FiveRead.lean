import FiniteHilbert.FiveClasses
import FiniteHilbert.LongScalarCanonical

/-! Reading the projective parameter over any coefficient field embedded in the complex numbers. -/
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {e : ℕ} (he : 5 < e) {a : ℕ → K} {p : ℂ[X]}


/-- The outer option records membership in the cubic family.
The inner option accounts for the point at infinity. -/
def recognize (a : ℕ → K) : Option (Option K) :=
  if a 3 = 0 then none else
  let p := centeredCoeff 3 a 2
  let q := centeredCoeff 3 a 3
  if p = 0 ∧ q = 0 then none else some (parameter p q)

theorem parameter_map (φ : K →+* ℂ) (x y : K) :
    (parameter x y).map φ = parameter (φ x) (φ y) := by
  by_cases hy : y = 0
  · simp [parameter,hy]
  have hn := (map_ne_zero_iff φ φ.injective).mpr hy
  simp [parameter,hy,hn,map_div₀,map_ofNat]

omit [DecidableEq K] in
theorem cubic_degree_iff (h : Reads φ 3 a p) :
    a 3 ≠ 0 ↔ p.natDegree = 3 := by
  rw [← map_ne_zero_iff φ φ.injective,h.coeff 3 le_rfl]
  constructor
  · intro h3
    exact le_antisymm h.bound (le_of_not_gt fun hlt ↦ h3 (coeff_eq_zero_of_natDegree_lt hlt))
  intro he
  rw [← he,← leadingCoeff]
  apply leadingCoeff_ne_zero.mpr
  intro h0
  simp [h0] at he

omit [DecidableEq K] in
theorem centered_cubic (h : Reads φ 3 a p) (h3 : a 3 ≠ 0) :
    atPolynomial (d := 5) (by decide) he.le p =
    atPolynomial (d := 5) (by decide) he.le
      (cubic (φ (centeredCoeff 3 a 2)) (φ (centeredCoeff 3 a 3))) := by
  have heq := (cubic_degree_iff h).mp h3
  have hn : p ≠ 0 := by intro hz; simp [hz] at heq
  obtain ⟨v,hv,ha,hc⟩ := centered_data h hn heq.symm
  rw [hc,hc,show 3-2 = 1 by decide,show 3-3 = 0 by decide,← depressed hv]
  exact (atPolynomial_eq _ he h.bound (by rw [split_degree])).mpr ha

end FiniteHilbert.LongScalar.Five
