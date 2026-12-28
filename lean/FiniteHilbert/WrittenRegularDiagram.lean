import FiniteHilbert.RegularCommandTop
import FiniteHilbert.RegularCommandLengths
import FiniteHilbert.RegularCommandPaths

/-! The nested lists passed to the printer have their interpretation on actual classes. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
variable {c : RegCommand}

def WrittenDiagram {A : Type*} [PartialOrder A] (c : RegCommand) (x : A) (S : Set A) :=
  ∃ f : S → WrittenKey, Function.Injective f ∧
    (∀ a, a.val = x → f a = c.top.write) ∧
    (∀ p, p ∈ c.vertices ↔ ∃ a, p = f a) ∧
    (∀ p q, (p,q) ∈ c.edges ↔ ∃ a b : S, b.val ⋖ a.val ∧ p = f a ∧ q = f b) ∧
    (∀ a b, c.reaches (f a) (f b) ↔ b.val ≤ a.val)

theorem RegCommand.written {x : Classes [1,c.size,2]} (hx : c.Source x) :
    WrittenDiagram c x (regularBelow x) := by
  obtain ⟨D,hD⟩ := model hx
  refine ⟨RegKey.write ∘ D.code,RegKey.write_injective.comp D.inj,
    fun a h ↦ congrArg RegKey.write (hD a h),?_,?_,?_⟩
  · intro p
    rw [vertices_eq,List.mem_map]
    constructor
    · rintro ⟨z,h,rfl⟩
      obtain ⟨a,rfl⟩ := (D.keys _).mp h
      exact ⟨a,rfl⟩
    rintro ⟨a,rfl⟩
    exact ⟨_,(D.keys _).mpr ⟨a,rfl⟩,rfl⟩
  · intro p q
    rw [mem_edge]
    constructor
    · rintro ⟨z,w,h,rfl,rfl⟩
      obtain ⟨a,b,he,rfl,rfl⟩ := D.steps.mp h
      exact ⟨a,b,he,rfl,rfl⟩
    rintro ⟨a,b,h,rfl,rfl⟩
    exact ⟨_,_,(D.step a b).mpr h,rfl,rfl⟩
  exact fun a b ↦ (c.lift_path _ _).trans (D.path a b)

theorem RegCommand.output {x : Classes [1,c.size,2]} (hx : c.Source x) :
    c.vertices.Nodup ∧ c.edges.Nodup ∧ (c.vertices.length,c.edges.length) = c.counts ∧
    c.counts = ((regularBelow x).ncard,inside (regularBelow x)) ∧
    WrittenDiagram c x (regularBelow x) :=
  ⟨c.distinct.1,c.distinct.2,c.lengths,counts_correct hx,written hx⟩

end FiniteHilbert.Segre.Collision
