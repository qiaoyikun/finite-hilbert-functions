import FiniteHilbert.InactiveBoundary
import FiniteHilbert.FiniteRegularLower
import FiniteHilbert.PencilCoreMap

/-! A uniform finiteness argument using the four-variable classification. -/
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

theorem small_locus (hn : n ≤ 4) : (locus n).Finite := by
  by_cases hp : 0 < n
  · let i := adjoin hp (by decide : 0 < 2) hn
    apply ((Set.finite_range fixed).preimage i.injective.injOn).subset
    intro y hy
    change i y ∈ Set.range fixed
    have hs : i y ∈ locus 4 := by
      rcases hn.eq_or_lt with he|hl
      · subst n
        have he : i y = y := by
          obtain ⟨A,ha⟩ := projection_in_orbit y
          exact Adds.eq hp (by decide) le_rfl ⟨A,A,ha,ha,Restricts.refl A,Restricts.refl A⟩
        rwa [he]
      obtain ⟨B,hB⟩ := projection_in_orbit (i y)
      rw [in_locus hB]
      apply singular_of_inactive
      rw [← active_full hB,(adjoin_spec hp _ hn y).2]
      exact (lt_of_le_of_lt (active_le y) hl).ne
    rcases core_full (i y) with ⟨j,hj⟩|⟨t,he⟩
    · exact ⟨j,hj.symm⟩
    exact (generic_regular t (he ▸ hs)).elim
  apply Set.finite_empty.subset
  intro y _
  have h : 0 < n ∧ 0 < 2 := by simpa [wellFormed] using (rep y).property.1
  exact (hp h.1).elim

theorem small_ideal (hn : n ≤ 4) (x : Classes [1,n,2]) : (Set.Iic x).Finite := by
  apply ((small_locus hn).union (regular_finite x)).subset
  intro y hy
  exact or_iff_not_imp_left.mpr fun h ↦ ⟨hy,h⟩

end FiniteHilbert.Segre.Compression
