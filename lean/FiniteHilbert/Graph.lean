import FiniteHilbert.Listing

open HilbertModality
namespace FiniteHilbert.Calculator

/-!
# Reading a certified adjacency list

The raw output is a list, so absence of duplicate labels and duplicate
arrows is part of the result. Vertices with no outgoing arrows are retained.
-/

def keys (A : Table) : List Key := A.map Prod.fst

def pairs (A : Table) : List (Key × Key) :=
  A.flatMap fun v ↦ v.2.map (Prod.mk v.1)

def edge (A : Table) (u v : Key) : Prop := (u,v) ∈ pairs A

def path (A : Table) := Relation.ReflTransGen (edge A)

def sizes (A : Table) : ℕ × ℕ := (A.length,(A.map (fun v ↦ v.2.length)).sum)

theorem sizes_eq (A : Table) : sizes A = ((keys A).length,(pairs A).length) := by
  simp [sizes,keys,pairs,List.length_flatMap]

theorem edge_iff (A : Table) (u v : Key) :
    edge A u v ↔ ∃ C, (u,C) ∈ A ∧ v ∈ C := by
  simp only [edge,pairs,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨w,C⟩,h,x,hx,he⟩
    obtain rfl := Prod.mk.inj he |>.1
    obtain rfl := Prod.mk.inj he |>.2
    exact ⟨C,h,hx⟩
  rintro ⟨C,h,hv⟩
  exact ⟨(u,C),h,v,hv,rfl⟩

namespace Listing

variable {P : Type} [PartialOrder P] (D : Listing P)

theorem keys_table : keys D.table = D.vertices.map D.name := by
  rw [keys,table,List.map_map]
  rfl

theorem keys_distinct : (keys D.table).Nodup :=
  D.keys_table.symm ▸ D.distinct.map D.unique

theorem mem_keys (k : Key) : k ∈ keys D.table ↔ ∃ x, D.name x = k := by
  simp [D.keys_table,D.complete]

theorem pairs_distinct : (pairs D.table).Nodup := by
  rw [pairs,List.nodup_flatMap]
  constructor
  · intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact ((D.nodup x).map D.unique).map (fun _ _ h ↦ (Prod.mk.inj h).2)
  apply List.pairwise_map.mp D.keys_distinct |>.imp
  intro a b h
  apply List.disjoint_iff_ne.mpr
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact fun he ↦ h (Prod.mk.inj he).1

theorem edges (u v : Key) :
    edge D.table u v ↔ ∃ x y, Arrow x y ∧ D.name x = u ∧ D.name y = v := by
  rw [edge_iff]
  constructor
  · rintro ⟨C,hc,hv⟩
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact ⟨x,y,(D.spec x y).mp hy,rfl,rfl⟩
  rintro ⟨x,y,h,rfl,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨x,D.complete x,rfl⟩,
    List.mem_map_of_mem ((D.spec x y).mpr h)⟩

theorem arrow_iff (x y : P) : edge D.table (D.name x) (D.name y) ↔ Arrow x y := by
  rw [D.edges]
  constructor
  · rintro ⟨u,v,hu,he,he'⟩
    rwa [← D.unique he,← D.unique he']
  exact fun h ↦ ⟨x,y,h,rfl,rfl⟩

theorem path_end (x : P) {v : Key} (hp : path D.table (D.name x) v) :
    ∃ y, D.name y = v ∧ y ≤ x := by
  induction hp with
  | refl => exact ⟨x,rfl,le_rfl⟩
  | tail _ h ih =>
    obtain ⟨y,hy,hx⟩ := ih
    obtain ⟨u,w,hw,hu,hv⟩ := (D.edges _ _).mp h
    obtain rfl := D.unique (hu.trans hy.symm)
    exact ⟨w,hv,(show w ⋖ u from hw).le.trans hx⟩

theorem path_iff [Finite P] (x y : P) :
    path D.table (D.name x) (D.name y) ↔ y ≤ x := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := D.path_end x h
    rwa [← D.unique hz]
  intro h
  exact Relation.ReflTransGen.lift D.name (fun i j ↦ (D.arrow_iff i j).mpr)
    ((reach_iff x y).mpr h)

private theorem length_of_bijection {α β : Type} [DecidableEq β] (l : List β)
    (hd : l.Nodup) (f : α → β) (hinj : Function.Injective f)
    (h : ∀ b, b ∈ l ↔ ∃ x, f x = b) : l.length = Nat.card α := by
  let g : α → ↥l.toFinset := fun x ↦ ⟨f x,List.mem_toFinset.mpr ((h _).mpr ⟨x,rfl⟩)⟩
  have hb : Function.Bijective g := by
    refine ⟨fun _ _ he ↦ hinj (congrArg Subtype.val he),?_⟩
    rintro ⟨b,hb⟩
    obtain ⟨x,rfl⟩ := (h b).mp (List.mem_toFinset.mp hb)
    exact ⟨x,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective g hb),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup hd]

theorem sizes_table : sizes D.table = (Nat.card P,coverCount P) := by
  rw [sizes_eq]
  refine Prod.ext (length_of_bijection _ D.keys_distinct D.name D.unique D.mem_keys) ?_
  refine length_of_bijection _ D.pairs_distinct
    (fun e : Edges P ↦ (D.name e.val.1,D.name e.val.2)) ?_ ?_
  · intro e f he
    exact Subtype.ext (Prod.ext (D.unique (Prod.mk.inj he).1) (D.unique (Prod.mk.inj he).2))
  rintro ⟨u,v⟩
  rw [← show edge D.table u v ↔ (u,v) ∈ pairs D.table from Iff.rfl,D.edges]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact ⟨⟨(x,y),h⟩,rfl⟩
  rintro ⟨⟨⟨x,y⟩,h⟩,he⟩
  exact ⟨x,y,h,(Prod.mk.inj he).1,(Prod.mk.inj he).2⟩

end Listing

end FiniteHilbert.Calculator
