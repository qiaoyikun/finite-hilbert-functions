import FiniteHilbert.GramSubmatrix
import FiniteHilbert.QuaternarySubsets

/-! Three values suffice for quadratics and four for cubics. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {R : Type} [CommRing R]

variable (A B : Gram R)

def quadratic (p : Fin 6 × Fin 6) : Fin 3 → R :=
  let f := read A B det₂ pairs p
  ![f 0 1,f 1 0,f 1 1]

def cubic (p : Fin 4 × Fin 4) : Fin 4 → R :=
  let f := read A B det₃ triples p
  ![f 0 1,f 1 0,f 1 1,f 1 (-1)]

variable (φ : R →+* ℂ)

theorem map_quadratic (p : Fin 6 × Fin 6) (i : Fin 3) :
    φ (quadratic A B p i) = probe two (coord (systemOf φ A B) pairs p) i := by
  have hd : ∀ M : Mat R 2, M.det = det₂ M := Matrix.det_fin_two
  fin_cases i <;> simp [quadratic,probe,two,map_read φ A B hd]
  all_goals rfl

theorem map_cubic (p : Fin 4 × Fin 4) (i : Fin 4) :
    φ (cubic A B p i) = probe three (coord (systemOf φ A B) triples p) i := by
  have hd : ∀ M : Mat R 3, M.det = det₃ M := Matrix.det_fin_three
  fin_cases i <;> simp [cubic,probe,three,map_read φ A B hd]
  all_goals rfl

variable [DecidableEq R]

theorem width_two (hi : Function.Injective φ) :
    measure (quadratic A B) = width (systemOf φ A B) 2 :=
  measure_eq φ hi complete_pairs two_inj _ (map_quadratic A B φ)

theorem width_three (hi : Function.Injective φ) :
    measure (cubic A B) = width (systemOf φ A B) 3 :=
  measure_eq φ hi complete_triples three_inj _ (map_cubic A B φ)

end FiniteHilbert.Segre.Four.Probe
