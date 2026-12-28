import FiniteHilbert.ChangeOrderedCover
import FiniteHilbert.RegularHasseRule

/-! Every ordered comparison with regular target detects algebra and polar covers. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
open SymSq SymSq.Minors Congruence RegularPencil
variable {A B : Projection n 2}

theorem ordered_cover (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (e : Fixed.Limit A B) (hy : y ∉ SingularPencil.locus n) :
    Fixed.Covers A B ↔ y ⋖ x := by
  obtain ⟨w,hw⟩ := Minors.normalize (mt (SingularPencil.in_locus hb).mpr hy)
  have hA := pull_invertible A (f := LinearMap.id) (g := w.toLinearMap)
    Function.bijective_id w.bijective
  have hB := pull_invertible B (f := LinearMap.id) (g := w.toLinearMap)
    Function.bijective_id w.bijective
  exact (covers_change w).symm.trans (chart_cover (lawOrbit_trans ha hA)
    (lawOrbit_trans hb hB) (e.post w.toLinearMap) hw)

theorem ordered_polar_cover {q : ℕ} {x' y' : Classes [1,n,q]}
    (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (e : Fixed.Limit A B) (hy : y ∉ SingularPencil.locus n)
    (px : DualPair x x') (py : DualPair y y') :
    Fixed.Covers A B ↔ y' ⋖ x' :=
  (ordered_cover ha hb e hy).trans (polar_cover px py).symm

end FiniteHilbert.Segre.Collision
