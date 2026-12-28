import FiniteHilbert.InactiveBoundary
import FiniteHilbert.QuaternaryCommon

/-! A continuum of singular sources with the same principal strict lower set. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {x y : Classes [1,n,2]}
open SingularPencil

open Four

def padded (hn : 5 ≤ n) : Classes [1,4,2] ↪o Classes [1,n,2] :=
  adjoin (by decide) (by decide) (by omega)

theorem padded_under (hn : 5 ≤ n) (t : Parameter) :
    y < padded hn (generic t) ↔ y ≤ padded hn (discrete 1) := by
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := adjoin_lower (by decide : 0 < 4) (by decide : 0 < 2)
      (show 4 ≤ n by omega) h.le (Set.mem_range_self _)
    exact (padded hn).le_iff_le.mpr (under_one.mp ((padded hn).lt_iff_lt.mp h))
  exact fun h ↦ h.trans_lt ((padded hn).lt_iff_lt.mpr (under_one.mpr le_rfl))

theorem padded_family (hn : 5 ≤ n) :
    ∃ (b : Classes [1,n,2]) (f : ℂ ↪ Classes [1,n,2]), ∀ t,
      (∀ {L : Blocks ℂ} {x : Classes [1,n,2]}, Represents L x → Thin L →
        f t ∈ locus n ∩ Set.Iio x) ∧
      Set.Iio (f t) = Set.Iic b ∧ Arrow (f t) b := by
  let f := padded hn ∘ generic ∘ chart
  have hi : Function.Injective f :=
    (padded hn).injective.comp (generic_injective.comp chart.injective)
  refine ⟨padded hn (discrete 1),⟨f,hi⟩,fun t ↦ ⟨?_,?_,?_⟩⟩
  · intro L x hx ht
    exact adjoin_below hx ht (by decide : 0 < 4) hn _
  · exact Set.ext fun _ ↦ padded_under hn (chart t)
  exact (adjoin_arrow (by decide) (by decide) (show 4 ≤ n by omega) _ _).mpr
    (generic_arrow.mpr rfl)

end FiniteHilbert.Segre.Compression
