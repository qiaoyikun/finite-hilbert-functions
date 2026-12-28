import FiniteHilbert.FlagSmall
import FiniteHilbert.Fixed

/-!
# The fixed orders and the two possible pairs of lengths
-/

namespace FiniteHilbert.Flags

open Fixed

theorem f6_count : Nat.card (Flag f6.Vertex) = 2 := by
  rw [small_count]
  decide

theorem f7short_count : Nat.card (Flag f7short.Vertex) = 13 := by
  rw [small_count]
  decide

theorem f7long_count : Nat.card (Flag f7long.Vertex) = 15 := by
  rw [small_count]
  decide

theorem f8_1_count : Nat.card (Flag f8_1.Vertex) = 1 := by
  rw [small_count]
  decide

theorem f8_2_count : Nat.card (Flag f8_2.Vertex) = 2 := by
  rw [small_count]
  decide

theorem f8_3_count : Nat.card (Flag f8_3.Vertex) = 3 := by
  rw [small_count]
  decide

theorem pencils_count : Nat.card (Flag pencils.Vertex) = 3 := by
  rw [small_count]
  decide

theorem f9tail_count : Nat.card (Flag f9tail.Vertex) = 30 := by
  rw [small_count]
  decide

theorem f12_count : Nat.card (Flag f12.Vertex) = 8 := by
  rw [small_count]
  decide

theorem pencils_lengths :
    multiplicity pencils.Vertex 4 = 1 ∧ multiplicity pencils.Vertex 5 = 2 := by
  rw [small_length,small_length]
  decide

theorem f9tail_lengths :
    multiplicity f9tail.Vertex 5 = 10 ∧ multiplicity f9tail.Vertex 6 = 20 := by
  rw [small_length,small_length]
  decide

theorem terminal_ways (i : Fin 10) :
    ways (terminal.enum i) = ![8,5,3,3,2,2,1,1,1,1] i := by
  rw [ways_eq_paths _ 10 i (by omega)]
  revert i
  decide

end FiniteHilbert.Flags
