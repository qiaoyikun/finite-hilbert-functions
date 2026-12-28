import FiniteHilbert.RegularCommandRows

/-! A path through encoded rows lifts uniquely at each vertex of the path. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
variable {c : RegCommand}

def RegCommand.reaches (c : RegCommand) :=
  Relation.ReflTransGen (fun p q ↦ (p,q) ∈ c.edges)

theorem RegCommand.mem_edge {p q : WrittenKey} :
    (p,q) ∈ c.edges ↔
    ∃ z w, (z,w) ∈ keyArrows c.size c.keys ∧ p = z.write ∧ q = w.write := by
  rw [edges_eq,List.mem_map]
  constructor
  · rintro ⟨⟨z,w⟩,h,e⟩
    exact ⟨z,w,h,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
  rintro ⟨z,w,h,rfl,rfl⟩
  exact ⟨(z,w),h,rfl⟩

theorem RegCommand.lift_path (c : RegCommand) (z w : RegKey) :
    c.reaches z.write w.write ↔ keyPath c.size c.keys z w := by
  constructor
  · have aux (p : WrittenKey) (h : c.reaches z.write p) :
        ∃ a, p = a.write ∧ keyPath c.size c.keys z a := by
      induction h with
      | refl => exact ⟨z,rfl,.refl⟩
      | tail _ h ih =>
        obtain ⟨a,rfl,ha⟩ := ih
        obtain ⟨b,d,he,e,rfl⟩ := mem_edge.mp h
        obtain rfl := RegKey.write_injective e
        exact ⟨d,rfl,ha.tail he⟩
    intro h
    obtain ⟨a,e,ha⟩ := aux _ h
    rwa [RegKey.write_injective e]
  exact Relation.ReflTransGen.lift RegKey.write (fun a b h ↦ mem_edge.mpr ⟨a,b,h,rfl,rfl⟩)

end FiniteHilbert.Segre.Collision
