import FiniteHilbert.ProjectionTable

/-! Products through degree three in ordinary monomial order. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
namespace FiniteHilbert.TernaryCubic.Input

open IntegralTable
abbrev Index (q : ℕ) := Fin 3 ⊕ Fin 6 ⊕ Fin q

def qq : Fin 3 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![1,3,4], ![2,4,5]]

def qu : Fin 3 → Fin 6 → Fin 10 :=
  ![![0,1,2,3,4,5], ![1,3,4,6,7,8], ![2,4,5,7,8,9]]

variable {R : Type} [CommRing R]

def squares (x : Fin 3 → R) : Fin 6 → R :=
  ![x 0*x 0,x 0*x 1,x 0*x 2,x 1*x 1,x 1*x 2,x 2*x 2]

def cubes (x : Fin 3 → R) : Fin 10 → R :=
  ![x 0*x 0*x 0,x 0*x 0*x 1,x 0*x 0*x 2,x 0*x 1*x 1,x 0*x 1*x 2,
    x 0*x 2*x 2,x 1*x 1*x 1,x 1*x 1*x 2,x 1*x 2*x 2,x 2*x 2*x 2]

theorem read_square (x : Fin 3 → R) (i j : Fin 3) :
    x i*x j = squares x (qq i j) := by
  fin_cases i <;> fin_cases j <;> simp [squares,qq] <;> ring

theorem read_cube (x : Fin 3 → R) (i : Fin 3) (j : Fin 6) :
    x i*squares x j = cubes x (qu i j) := by
  fin_cases i <;> fin_cases j <;> simp [squares,cubes,qu] <;> ring

variable {q : ℕ}

def liftTop (i : Fin q) : Index q := .inr (.inr i)

def products (u : Fin 10 → Entry (Fin q)) : Index q → Index q → Entry (Index q)
  | .inl i, .inl j => atom (.inr (.inl (qq i j)))
  | .inl i, .inr (.inl j) | .inr (.inl j), .inl i => rename liftTop (u (qu i j))
  | _, _ => []

def table (u : Fin 10 → Entry (Fin q)) := number (products u)

def words (x : Fin 3 → R) (y : Fin q → R) : Index q → R :=
  Sum.elim x (Sum.elim (squares x) y)

theorem square_mem {I : Ideal R} {x : Fin 3 → R} (hx : ∀ i, x i ∈ I) (j : Fin 6) :
    squares x j ∈ I^2 := by
  rw [sq]
  fin_cases j <;> exact Ideal.mul_mem_mul (hx _) (hx _)

theorem cube_mem {I : Ideal R} {x : Fin 3 → R} (hx : ∀ i, x i ∈ I) (j : Fin 10) :
    cubes x j ∈ I^3 := by
  rw [pow_succ,sq]
  fin_cases j <;> exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (hx _) (hx _)) (hx _)

end FiniteHilbert.TernaryCubic.Input
