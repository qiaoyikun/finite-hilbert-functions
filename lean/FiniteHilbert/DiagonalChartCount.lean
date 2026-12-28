import FiniteHilbert.ChartFiberCount
import FiniteHilbert.DistinctDiagonal
import FiniteHilbert.DiagonalProducts

/-! Count slopes for the actual radical laws in the companion's diagonal family. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
open SymSq

def family (x : ℂ) := law (Diagonal.pencil (slopes x))

theorem family_products (x : ℂ) (i j : Fin 4) :
    family x (Diagonal.generator i) (Diagonal.generator j) =
      if j = i then Diagonal.basic 4 0 + (slopes x i) • Diagonal.basic 4 1 else 0 :=
  Diagonal.products (slopes x) i j

theorem family_iff : family x ∈ orbit (generic t) ↔ x ∈ fiber t := by
  rw [mem_fiber]
  constructor
  · intro h
    have hi := Diagonal.injective_of_generic h
    exact ⟨good_iff.mpr hi,(simple_represents hi).unique ((Diagonal.law_iff _ _).mp h)⟩
  rintro ⟨h,he⟩
  rw [← he]
  exact (Diagonal.law_iff _ _).mpr (simple_represents (good_iff.mp h))

theorem family_count (t : Parameter) :
    {x | family x ∈ orbit (generic t)}.Finite ∧
    {x | family x ∈ orbit (generic t)}.ncard =
      if t.val = some 0 ∨ t.val = none then 2 else 6 := by
  rw [show {x | family x ∈ orbit (generic t)} = fiber t from Set.ext fun _ ↦ family_iff]
  exact fiber_count t

end FiniteHilbert.Segre.Four.Chart
