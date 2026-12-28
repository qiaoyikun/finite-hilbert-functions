import FiniteHilbert.CyclicKeyModel
import FiniteHilbert.SimpleRegularCount

/-! Recover a simple source by adjoining a fresh vertex to the cyclic diagram. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
open Four

theorem simple_fresh (n m : ℕ) : RegKey.simple ∉ cyclicKeys n m := by
  rw [cyclicKeys,List.mem_append,mem_duoKeys,mem_oneKeys]
  rintro (⟨P,Q,h⟩|⟨S,h⟩) <;> cases h

def extendNode (x : Classes [1,n,2]) : Option (regularBelow y) → Classes [1,n,2]
  | none => x
  | some a => a.val

def extendKey (D : KeyModel y ks) : Option (regularBelow y) → RegKey
  | none => .simple
  | some a => D.code a

theorem extendKeys (D : KeyModel y ks) :
    z ∈ RegKey.simple :: ks ↔ ∃ a, z = extendKey D a := by
  rw [List.mem_cons,D.keys]
  constructor
  · rintro (rfl|⟨a,rfl⟩)
    · exact ⟨none,rfl⟩
    exact ⟨some a,rfl⟩
  rintro ⟨_|a,rfl⟩
  · exact .inl rfl
  exact .inr ⟨a,rfl⟩

theorem extendNodes (hn : 3 ≤ n) (hu : Function.Injective u) (hx : Represents (singles u) x)
    (t : Classes [1,n,2]) :
    t ∈ regularBelow x ↔ ∃ a : Option (regularBelow (firstPair hn)), t = extendNode x a := by
  rw [simple_below hn hu hx,Set.mem_insert_iff]
  constructor
  · rintro (rfl|h)
    · exact ⟨none,rfl⟩
    exact ⟨some ⟨t,h⟩,rfl⟩
  rintro ⟨_|a,rfl⟩
  · exact .inl rfl
  exact .inr a.property

theorem extend_eq (D : KeyModel y ks) (h : y < x) (fresh : RegKey.simple ∉ ks)
    (a b : Option (regularBelow y)) :
    extendKey D a = extendKey D b ↔ extendNode x a = extendNode x b := by
  have hk (v : regularBelow y) : D.code v ≠ RegKey.simple :=
    fun e ↦ fresh ((D.keys _).mpr ⟨v,e.symm⟩)
  have hv (v : regularBelow y) : v.val ≠ x := (lt_of_le_of_lt v.property.1 h).ne
  cases a <;> cases b
  · exact iff_of_true rfl rfl
  · exact iff_of_false (hk _).symm (hv _).symm
  · exact iff_of_false (hk _) (hv _)
  exact D.inj.eq_iff.trans Subtype.ext_iff

end FiniteHilbert.Segre.Collision
