import FiniteHilbert.CyclicPair
import FiniteHilbert.SimpleRegularOrder

/-! A simple pencil has a unique regular lower cover as soon as n ≥ 3. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
open Four
variable {m : ℕ}

abbrev firstPair (hn : 3 ≤ n) := cyclicPair (by decide : 0 < 1) (by omega : 1 < n)

theorem firstPair_lt (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) : firstPair hn < x := by
  have hp : Represents (pairBlocks n 1) (firstPair hn) := pair_rep _ _
  constructor
  · exact (simple_le (by omega) hu hx hp).mpr (.inr ((pair_le _ _ hp).mp le_rfl))
  intro h
  have hs := support_le hp hx h
  rw [pair_card,Diagonal.support_card hu] at hs
  omega

theorem simple_lt (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) (hy : y ∉ SingularPencil.locus n) :
    y < x ↔ y ≤ firstPair hn := by
  obtain ⟨M,hm⟩ := (Segre.regular_iff y).mp hy
  exact ⟨fun h ↦ (pair_le _ _ hm).mpr
    (((simple_le (by omega) hu hx hm).mp h.le).resolve_left h.ne'),fun h ↦
      h.trans_lt (firstPair_lt hn hu hx)⟩

theorem simple_cover (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) (hy : y ∉ SingularPencil.locus n) :
    y ⋖ x ↔ y = firstPair hn := by
  constructor
  · intro h
    exact ((simple_lt hn hu hx hy).mp h.lt).eq_or_lt.resolve_right
      fun h' ↦ h.2 h' (firstPair_lt hn hu hx)
  rintro rfl
  refine ⟨firstPair_lt hn hu hx,fun z hz hzx ↦ ?_⟩
  have hr : z ∉ SingularPencil.locus n :=
    fun h ↦ hy (SingularPencil.lower _ hz.le h)
  exact hz.not_ge ((simple_lt hn hu hx hr).mp hzx)

end FiniteHilbert.Segre.Collision
