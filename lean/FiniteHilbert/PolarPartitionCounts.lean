import FiniteHilbert.PolarRegularNodes
import FiniteHilbert.SimpleRegularEdges

/-! Relate the directed edges to the existing cover count on both sides of polarity. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

open Four SymSq
variable {q : ℕ} {x' : Classes [1,n,q]}

theorem regular_edges (x : Classes [1,n,2]) :
    inside (regularBelow x) = coverCount (regularBelow x) := by
  have h := count_inside (fun y : regularBelow x ↦ y.val) Subtype.val_injective
    (fun _ _ ↦ below_cover.symm)
  rwa [Subtype.range_coe] at h

theorem polar_below_cover (hx : DualPair x x') {p w : polarBelow x'} :
    w ⋖ p ↔ w.val ⋖ p.val := by
  obtain ⟨a,rfl⟩ := (polarIso hx).surjective p
  obtain ⟨b,rfl⟩ := (polarIso hx).surjective w
  rw [(polarIso hx).map_covBy,below_cover,
    polar_cover (polarIso_spec hx a) (polarIso_spec hx b)]

theorem polar_numbers (hx : DualPair x x') :
    (polarBelow x').ncard = (regularBelow x).ncard ∧
    inside (polarBelow x') = inside (regularBelow x) := by
  refine ⟨Nat.card_congr (polarIso hx).symm.toEquiv,?_⟩
  have h := count_inside (fun y : polarBelow x' ↦ y.val) Subtype.val_injective
    (fun _ _ ↦ (polar_below_cover hx).symm)
  rw [Subtype.range_coe] at h
  rw [h,regular_edges]
  exact coverCount_congr (polarIso hx).symm

theorem polar_simple (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) (hp : DualPair x x') :
    (polarBelow x').ncard = partCount n + partCount (n-1) ∧
    inside (polarBelow x') = partEdges n + partEdges (n-1) + partCount (n-1) := by
  rw [(polar_numbers hp).1,(polar_numbers hp).2]
  exact simple_numbers hn hu hx

end FiniteHilbert.Segre.Collision
