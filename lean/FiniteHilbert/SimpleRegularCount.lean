import FiniteHilbert.CyclicPairCount

/-! Simple sources have the same strict regular lower set, with a greatest element. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
open Four
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

theorem simple_below (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) :
    regularBelow x = insert x (regularBelow (firstPair hn)) := by
  ext y
  constructor
  · intro h
    rcases h.1.eq_or_lt with e|e
    · exact .inl e
    exact .inr ⟨(simple_lt hn hu hx h.2).mp e,h.2⟩
  rintro (rfl|h)
  · exact ⟨le_rfl,hx.regular⟩
  exact ⟨(simple_lt hn hu hx h.2).mpr h.1 |>.le,h.2⟩

theorem simple_count (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) :
    (regularBelow x).ncard = partCount n + partCount (n-1) := by
  have h : x ∉ regularBelow (firstPair hn) := fun h ↦ (firstPair_lt hn hu hx).not_ge h.1
  rw [simple_below hn hu hx,Set.ncard_insert_of_notMem h (regular_finite _),first_count]
  have hp := partCount_pos n
  omega

theorem simple_inter {v : Vec n} (hn : 3 ≤ n) (hu : Function.Injective u)
    (hv : Function.Injective v) (hx : Represents (singles u) x)
    (hy : Represents (singles v) y) (h : x ≠ y) :
    regularBelow x ∩ regularBelow y = regularBelow (firstPair hn) := by
  rw [simple_below hn hu hx,simple_below hn hv hy]
  ext z
  simp only [Set.mem_inter_iff,Set.mem_insert_iff]
  exact ⟨fun h' ↦ h'.1.elim (fun p ↦ h'.2.resolve_left fun q ↦ h (p.symm.trans q)) id,
    fun h' ↦ ⟨.inr h',.inr h'⟩⟩

end FiniteHilbert.Segre.Collision
