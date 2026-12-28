import FiniteHilbert.SmallSupportWeights
import FiniteHilbert.CyclicEnvelope

/-! Split the larger mass and then use one exceptional collision. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m q : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

open scoped Classical

def tripleBlocks (n m : ℕ) : Blocks ℂ := [(0,m),(1,1),(2,n-m-1)]

theorem triple_admissible (hp : 0 < m) (hh : m+2 ≤ n) :
    Admissible (tripleBlocks n m) ∧ size (tripleBlocks n m) = n ∧
    Thin (tripleBlocks n m) ∧ (rootsOf (tripleBlocks n m)).card = 3 := by
  have hv : valid (tripleBlocks n m) := by
    simp [tripleBlocks,valid_cons,hp]
    omega
  have ht : Thin (tripleBlocks n m) := by norm_num [Thin,tripleBlocks]
  have he : size (tripleBlocks n m) = n := by simp [size,tripleBlocks]; omega
  refine ⟨thin_admissible hv ht (by omega),he,ht,?_⟩
  norm_num [rootsOf,tripleBlocks]

theorem above_small (hn : 3 ≤ n) (hx : Represents L x) (hc : (rootsOf L).card ≤ 2) :
    ∃ (y : Classes [1,n,2]) (M : Blocks ℂ),
      Represents M y ∧ Thin M ∧ (rootsOf M).card = 3 ∧ x < y := by
  obtain ⟨m,hp,hh,a,b,hw⟩ := small_weights hn hx hc
  obtain ⟨ha,he,ht,hr⟩ := triple_admissible hp hh
  obtain ⟨y,hy⟩ := (admissible_iff he).mp ha
  have hl : x ≤ y := by
    refine (ht.regular_iff hy hx).mpr ⟨_,Or.inr ⟨0,a,b,rfl⟩,?_⟩
    rw [exception_total,he,hw]
    norm_num [tripleBlocks,total_cons]
  exact ⟨y,_,hy,ht,hr,lt_of_le_not_ge hl fun h ↦
    (by have := support_le hx hy h; omega)⟩

end FiniteHilbert.Segre.Compression
