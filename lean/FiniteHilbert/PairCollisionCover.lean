import FiniteHilbert.OneRootLayer
import FiniteHilbert.CollisionCoverCriterion
import FiniteHilbert.PartitionCoordinates

/-! A cover joining the partition layers is characterized by equality at every cut. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}
open Deformation
variable {S T : NonColumn n}

theorem cross_cover (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) (S : NonColumn n) :
    oneNode S ⋖ duoNode hm hr hs P Q ↔ partTail P + partTail Q = partTail S.val := by
  obtain ⟨R,hR,hP,he,h⟩ := duo_model hm hr hs P Q
  obtain ⟨R',hR',hS,he',h'⟩ := one_model S
  rw [hR.drop_iff hR' hP hS (by simp [he,he']),h,h',cross_order,he,he']
  have hstep : RootStep (({0,1} : Finset ℂ).card) (({0} : Finset ℂ).card) :=
    .inl ⟨by simp,by simp⟩
  exact ⟨fun g ↦ g.2.2,fun e ↦ ⟨e.le,hstep,e⟩⟩

theorem cross_unique (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (h : oneNode S ⋖ duoNode hm hr hs P Q)
    (k : oneNode T ⋖ duoNode hm hr hs P Q) : S = T := by
  have e := ((cross_cover hm hr hs P Q S).mp h).symm.trans ((cross_cover hm hr hs P Q T).mp k)
  exact one_injective n (le_antisymm ((one_order T S).mpr e.ge) ((one_order S T).mpr e.le))

end FiniteHilbert.Segre.Collision
