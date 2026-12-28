import FiniteHilbert.ExceptionTotals
import FiniteHilbert.CyclicRegularOrder

/-! An exact description of all regular limits of a simple spectrum. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
open Four

theorem simple_le (hn : 2 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) (hy : Represents M y) :
    y ≤ x ↔ x = y ∨ TwoWeights n 1 M := by
  have hr := (thin_singles hu).regular_iff hx hy
  constructor
  · intro h
    rcases hr.mp h with ⟨f,(⟨a,b,c,d,hd,hp,rfl⟩ | ⟨a,b,c,rfl⟩),he⟩
    · left
      apply (hx.eq_iff hy).mpr
      refine ⟨a,b,c,d,hd,hp,?_⟩
      have hj (i : Fin n) : a + b*u i ≠ 0 :=
        hp (u i,1) (List.mem_ofFn.mpr ⟨i,rfl⟩)
      have hi : Function.Injective (Segre.move a b c d ∘ u) :=
        fun i j e ↦ hu ((move_inj hd (hj i) (hj j)).mp e)
      change (relabel (singles u) (Segre.move a b c d)).Perm M
      rw [relabel_singles] at he ⊢
      exact reduced_perm hi hy.properties.1.1 he
    · right
      rw [TwoWeights,← he]
      exact simple_weights hu (by omega) a b c
  rintro (rfl|⟨b,c,he⟩)
  · exact le_rfl
  let i : Fin n := ⟨0,by omega⟩
  have hm : u i ∈ rootsOf (singles u) := by
    rw [Diagonal.support]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h := le_antisymm (reduced_total hu (u i)) (total_pos hx.properties.1.1 hm)
  refine hr.mpr ⟨_,Or.inr ⟨u i,b,c,rfl⟩,?_⟩
  rw [exception_total,Diagonal.size_singles,h,he]

end FiniteHilbert.Segre.Collision
