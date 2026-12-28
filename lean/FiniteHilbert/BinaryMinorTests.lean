import FiniteHilbert.GramWidths

/-! The same quadratic rank test serves degree two and the Hessian in degree three. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {R : Type} [CommRing R]

def coefficients (v : Fin 3 → R) : Fin 3 → R :=
  ![v 1,v 2 - v 1 - v 0,v 0]

/-- Use twice the cubic coefficients to avoid division by two. -/
def hessian (v : Fin 4 → R) : Fin 3 → R :=
  let a := 2*v 1
  let b := v 2 - v 3 - 2*v 0
  let c := v 2 + v 3 - 2*v 1
  let d := 2*v 0
  ![3*a*c-b^2,9*a*d-b*c,3*b*d-c^2]

def delta (u : Fin 3 → R) := 4*u 0*u 2 - u 1^2

def qrank [DecidableEq R] (u : Fin 3 → R) :=
  if delta u ≠ 0 then 2 else if u = 0 then 0 else (1 : ℕ)

variable (φ : R →+* ℂ)

theorem map_coefficients (v : Fin 3 → R) :
    ColumnRank.extend φ (coefficients v) = coefficients (ColumnRank.extend φ v) := by
  funext i
  fin_cases i <;> simp [coefficients,ColumnRank.extend]

theorem map_hessian (v : Fin 4 → R) :
    ColumnRank.extend φ (hessian v) = hessian (ColumnRank.extend φ v) := by
  funext i
  fin_cases i <;> simp [hessian,ColumnRank.extend,map_ofNat]

theorem map_delta (v : Fin 3 → R) : φ (delta v) = delta (ColumnRank.extend φ v) := by
  simp [delta,ColumnRank.extend,map_ofNat]

theorem map_qrank [DecidableEq R] (hi : Function.Injective φ) (v : Fin 3 → R) :
    qrank v = qrank (ColumnRank.extend φ v) := by
  have hn : ColumnRank.extend φ v = 0 ↔ v = 0 := by
    constructor
    · intro h
      funext i
      exact hi ((congrFun h i).trans (map_zero φ).symm)
    rintro rfl
    exact funext fun _ ↦ map_zero φ
  unfold qrank
  have hz : φ (delta v) = 0 ↔ delta v = 0 := by rw [← map_zero φ,hi.eq_iff]
  simp only [← map_delta,ne_eq,hz,hn]

end FiniteHilbert.Segre.Four.Probe
