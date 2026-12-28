import FiniteHilbert.PencilOrbit
import FiniteHilbert.PolynomialTests

/-! Intrinsic polynomial tests on a pencil of conics. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace FiniteHilbert.Pencils

def PolyFamily {m : ℕ} (F : Law m → Pair) :=
  ∀ v, PolyOn lawCoordinates (fun z ↦ (F z v).1) ∧ PolyOn lawCoordinates (fun z ↦ (F z v).2)

structure Test (p : Pair → ℂ) : Prop where
  poly : ∀ {m} {F : Law m → Pair}, PolyFamily F → PolyOn lawCoordinates (fun z ↦ p (F z))

namespace Test

variable {p q : Pair → ℂ}

theorem const (x : ℂ) : Test (fun _ ↦ x) := by constructor;intro m F _;exact PolyOn.const _ _

theorem fst (v : V) : Test (fun P ↦ (P v).1) := by constructor;intro m F h;exact (h v).1

theorem snd (v : V) : Test (fun P ↦ (P v).2) := by constructor;intro m F h;exact (h v).2

theorem add (hp : Test p) (hq : Test q) : Test (fun P ↦ p P + q P) := by
  constructor
  intro m F h
  exact (hp.poly h).add (hq.poly h)

theorem sub (hp : Test p) (hq : Test q) : Test (fun P ↦ p P - q P) := by
  constructor
  intro m F h
  exact (hp.poly h).sub (hq.poly h)

theorem mul (hp : Test p) (hq : Test q) : Test (fun P ↦ p P * q P) := by
  constructor
  intro m F h
  exact (hp.poly h).mul (hq.poly h)

theorem pow (hp : Test p) (n : ℕ) : Test (fun P ↦ (p P)^n) := by
  constructor
  intro m F h
  exact (hp.poly h).pow n

end Test

def Approaches (P Q : Pair) := ∀ p : Pair → ℂ, Test p → (∀ R, Weak P R → p R = 0) → p Q = 0

structure Separates (p : Pair → ℂ) (S T : List (Fin 8)) : Prop where
  poly : Test p
  vanish : ∀ i ∈ S, ∀ R, Weak (shape i) R → p R = 0
  nonzero : ∀ j ∈ T, p (shape j) ≠ 0

theorem Separates.exclude {p : Pair → ℂ} {S T} (h : Separates p S T)
    {i j} (hd : Approaches (shape i) (shape j)) : i ∈ S → j ∉ T :=
  fun hi hj ↦ h.nonzero _ hj (hd p h.poly (h.vanish _ hi))

def form (a b : ℂ) (x : V) (P : Pair) := a*(P x).1+b*(P x).2
def polar (a b : ℂ) (x y : V) (P : Pair) :=
  form a b (x+y) P - form a b x P - form a b y P

theorem form_poly (a b : ℂ) (x : V) : Test (form a b x) :=
  ((Test.const a).mul (Test.fst x)).add ((Test.const b).mul (Test.snd x))

theorem polar_poly (a b : ℂ) (x y : V) : Test (polar a b x y) :=
  ((form_poly a b (x+y)).sub (form_poly a b x)).sub (form_poly a b y)

def X : V := (1,0,0)
def Y : V := (0,1,0)
def Z : V := (0,0,1)

theorem out (h : W →ₗ[ℂ] W) (v : W) :
    h v = (v.1*(h (1,0)).1 + v.2*(h (0,1)).1, v.1*(h (1,0)).2 + v.2*(h (0,1)).2) :=
  expand_out h v

end FiniteHilbert.Pencils
