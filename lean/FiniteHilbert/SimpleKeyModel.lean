import FiniteHilbert.SimpleKeyExtension
import FiniteHilbert.SimplePencilCalculator

/-! The additional simple vertex contributes just the arrow to the top cyclic pair. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
open Four

def simpleKeys (n : ℕ) : List RegKey :=
  if n = 2 then cyclicKeys n 1 else .simple :: cyclicKeys n 1

theorem extendLower (hn : 3 ≤ n) (hu : Function.Injective u) (hx : Represents (singles u) x)
    (D : KeyModel (firstPair hn) ks)
    (ht : ∀ a, a.val = firstPair hn → D.code a = topKey n 1)
    (a : Option (regularBelow (firstPair hn))) (z : RegKey) :
    z ∈ lowerKeys n (extendKey D a) ↔
      ∃ b : Option (regularBelow (firstPair hn)), extendNode x b ⋖ extendNode x a ∧
        z = extendKey D b := by
  cases a with
  | none =>
    rw [extendKey,lowerKeys,List.mem_singleton]
    constructor
    · intro e
      have h : firstPair hn ∉ SingularPencil.locus n := (pair_rep _ _).regular
      let b : regularBelow (firstPair hn) := ⟨firstPair hn,le_rfl,h⟩
      exact ⟨some b,(simple_cover hn hu hx h).mpr rfl,e.trans (ht b rfl).symm⟩
    rintro ⟨_|b,he,rfl⟩
    · exact (he.lt.ne rfl).elim
    exact ht b ((simple_cover hn hu hx b.property.2).mp he)
  | some a =>
    rw [extendKey,D.lower]
    constructor
    · rintro ⟨b,h,rfl⟩
      exact ⟨some b,h,rfl⟩
    rintro ⟨_|b,h,rfl⟩
    · exact ((firstPair_lt hn hu hx).not_ge (h.le.trans a.property.1)).elim
    exact ⟨b,h,rfl⟩

def simpleTop (n : ℕ) := if n = 2 then topKey n 1 else RegKey.simple

theorem simpleKeyModel_top (hn : 2 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) :
    ∃ D : KeyModel x (simpleKeys n), ∀ a, a.val = x → D.code a = simpleTop n := by
  obtain ⟨D,hD⟩ := cyclicKeyModel (by decide : 0 < 1) (by omega : 1 < n)
  by_cases e : n = 2
  · subst n
    rw [simple_two hu hx,simpleKeys,if_pos rfl,simpleTop,if_pos rfl]
    exact ⟨D,hD⟩
  rw [simpleKeys,if_neg e,simpleTop,if_neg e]
  have ht : 3 ≤ n := by omega
  obtain ⟨E,hE⟩ := descendKeys (extendNode x) (extendKey D) (extendNodes ht hu hx)
    (extend_eq D (firstPair_lt ht hu hx) (simple_fresh n 1))
    (List.nodup_cons.mpr ⟨simple_fresh n 1,D.distinct⟩) (fun _ ↦ extendKeys D)
    (extendLower ht hu hx D hD)
  exact ⟨E,fun a e ↦ hE none a e⟩

theorem simpleKeyModel (hn : 2 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) : Nonempty (KeyModel x (simpleKeys n)) :=
  ⟨(simpleKeyModel_top hn hu hx).choose⟩

end FiniteHilbert.Segre.Collision
