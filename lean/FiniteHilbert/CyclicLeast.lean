import FiniteHilbert.CyclicIncoming
import FiniteHilbert.BinaryChildren

/-! The least cyclic class above any pencil and the finite convex determinant fibres. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

theorem lift_iff {w : Classes H} :
    x ≤ liftClass D hn w ↔
      x ∈ SingularPencil.locus n ∨
      ∃ h : x ∉ SingularPencil.locus n, detMap D hn ⟨x,h⟩ ≤ w := by
  by_cases hs : x ∈ SingularPencil.locus n
  · obtain ⟨_,hr,ht⟩ := lift_mem D hn w
    exact iff_of_true (Compression.singular_below hr ht hs).le (.inl hs)
  simp only [hs,false_or,not_false_eq_true,exists_true_left]
  exact (connection D hn ⟨x,hs⟩ w).symm

theorem finite_fibre (v : Classes H) :
    {a : RegularClasses n | detMap D hn a = v}.Finite := by
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    (regular_finite (liftClass D hn v))
  intro a ha
  exact ⟨(connection D hn a v).mp (le_of_eq ha),a.property⟩

theorem greatest (v : Classes H) :
    IsGreatest {a : RegularClasses n | detMap D hn a = v} (cyclic D hn v) :=
  ⟨det_cyclic D hn v,fun a ha ↦ (connection D hn a v).mp (le_of_eq ha)⟩

theorem convex_fibre {a b c : RegularClasses n} (hab : a ≤ b) (hbc : b ≤ c)
    (h : detMap D hn a = detMap D hn c) : detMap D hn b = detMap D hn c :=
  le_antisymm ((detMap D hn).monotone hbc) (h ▸ (detMap D hn).monotone hab)

def leastValue (x : Classes [1,n,2]) : Classes H :=
  if h : x ∈ SingularPencil.locus n then D.one else detMap D hn ⟨x,h⟩

theorem leastValue_le {w : Classes H} :
    leastValue D hn x ≤ w ↔ x ≤ liftClass D hn w := by
  rw [leastValue,lift_iff]
  split
  next hs => exact iff_of_true (D.bot (by omega) w) (.inl hs)
  next hs => simp [hs]

theorem least_above (x : Classes [1,n,2]) :
    IsLeast (Set.Ici x ∩ cyclicSet n) (liftClass D hn (leastValue D hn x)) := by
  refine ⟨⟨(leastValue_le D hn).mp le_rfl,lift_mem D hn _⟩,?_⟩
  rintro y ⟨h,hy⟩
  rw [← range_lift D hn] at hy
  obtain ⟨w,rfl⟩ := hy
  exact (lift_le D hn).mpr ((leastValue_le D hn).mpr h)

end FiniteHilbert.Segre.Determinants
