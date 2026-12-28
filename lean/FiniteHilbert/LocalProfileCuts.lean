import FiniteHilbert.TailDominance

/-! Compare a single root in each record, even over different label types. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K K' : Type*} {rows : List (Blocks K)} {other : List (Blocks K')} {a : K} {b : K'}

theorem Ranked.local_iff (hr : Ranked rows) (hs : Ranked other) :
    profile rows.flatten a ≤ profile other.flatten b ↔
    ∀ c, total (rows.drop c).flatten a ≤ total (other.drop c).flatten b := by
  constructor
  · intro h c
    let j := maxAt (rows.drop c).flatten a
    have hu := (h j).trans (hs.cut_le c b j)
    rw [hr.cut_eq c a] at hu
    exact Nat.le_of_add_le_add_left hu
  intro h j
  obtain ⟨c,he⟩ := hs.contact b j
  rw [he]
  exact (hr.cut_le c a j).trans (Nat.add_le_add_left (h c) _)

theorem Ranked.local_eq (hr : Ranked rows) (hs : Ranked other)
    (he : profile rows.flatten a = profile other.flatten b) (c : ℕ) :
    total (rows.drop c).flatten a = total (other.drop c).flatten b :=
  le_antisymm ((hr.local_iff hs).mp he.le c) ((hs.local_iff hr).mp he.ge c)

end FiniteHilbert.Segre.Collision
