import FiniteHilbert.RegularCommandRows

/-! Cardinalities and non-repetition after writing the keys in the machine format. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
variable {c : RegCommand}

theorem writePair_injective : Function.Injective (Prod.map RegKey.write RegKey.write) :=
  fun _ _ h ↦ Prod.ext (RegKey.write_injective (congrArg Prod.fst h))
    (RegKey.write_injective (congrArg Prod.snd h))

theorem RegCommand.distinct (c : RegCommand) : c.vertices.Nodup ∧ c.edges.Nodup := by
  obtain ⟨x,h⟩ := c.realized
  obtain ⟨hv,he,_⟩ := diagram h
  rw [vertices_eq,edges_eq]
  exact ⟨hv.map RegKey.write_injective,he.map writePair_injective⟩

theorem RegCommand.lengths (c : RegCommand) :
    (c.vertices.length,c.edges.length) = c.counts := by
  rw [vertices_eq,edges_eq,List.length_map,List.length_map]
  exact c.sizes

end FiniteHilbert.Segre.Collision
