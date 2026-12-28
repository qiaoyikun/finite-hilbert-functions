import FiniteHilbert.CubicEquation
import Mathlib.Data.Sym.Card

/-!
# Unordered triples on a subspace

A symmetric trilinear form on W is determined by one entry per
multiset of three basis elements. Repeated indices are allowed.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

namespace Solution

variable (C : Solution A t)

theorem unordered_pair {x y z u v : V} (h : ({y,z} : Multiset V) = {u,v}) :
    C.val x y z = C.val x u v := by
  have hy : y = u ∨ y = v := by
    have hm : y ∈ ({u,v} : Multiset V) := h ▸ (by simp : y ∈ ({y,z} : Multiset V))
    simpa using hm
  rcases hy with rfl|rfl
  · have hz : z = v := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
    rw [hz]
  · change y ::ₘ z ::ₘ 0 = u ::ₘ y ::ₘ 0 at h
    rw [Multiset.cons_swap u y] at h
    have hz : z = u := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
    rw [hz,C.last]

theorem unordered {x y z u v w : V} (h : ({x,y,z} : Multiset V) = {u,v,w}) :
    C.val x y z = C.val u v w := by
  have hx : x = u ∨ x = v ∨ x = w := by
    have hm : x ∈ ({u,v,w} : Multiset V) := h ▸ (by simp : x ∈ ({x,y,z} : Multiset V))
    simpa using hm
  rcases hx with rfl|rfl|rfl
  · exact C.unordered_pair ((Multiset.cons_inj_right _).mp h)
  · change x ::ₘ y ::ₘ z ::ₘ 0 = u ::ₘ x ::ₘ w ::ₘ 0 at h
    rw [Multiset.cons_swap u x] at h
    rw [C.first u]
    exact C.unordered_pair ((Multiset.cons_inj_right _).mp h)
  · change x ::ₘ y ::ₘ z ::ₘ 0 = u ::ₘ v ::ₘ x ::ₘ 0 at h
    rw [Multiset.cons_swap v x,Multiset.cons_swap u x] at h
    rw [← C.cycle x u v]
    exact C.unordered_pair ((Multiset.cons_inj_right _).mp h)

theorem extend {W : Submodule ℂ V} {ι : Type} (b : Basis ι ℂ W)
    (h : ∀ i j k, C.val (b i).val (b j).val (b k).val = 0) :
    ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0 := by
  intro x hx y hy z hz
  apply C.on_basis b _ hx
  intro i
  rw [C.cycle]
  apply C.on_basis b _ hy
  intro j
  rw [C.cycle]
  apply C.on_basis b _ hz
  intro k
  rw [C.cycle]
  exact h i j k

end Solution

theorem restriction_set [FiniteDimensional ℂ V] (W : Submodule ℂ V) :
    ∃ S : Set (Triple V), S.Finite ∧ S.ncard ≤ monomialCount (finrank ℂ W) 3 ∧
    ∀ C : Solution A t, (∀ p ∈ S, C.val p.1 p.2.1 p.2.2 = 0) →
      ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0 := by
  let d := finrank ℂ W
  let b := finBasis ℂ W
  let v := fun i : Fin d ↦ (b i).val
  have hs (s : Sym (Fin d) 3) : ∃ i j k, (s : Multiset (Fin d)) = {i,j,k} :=
    Multiset.card_eq_three.mp s.property
  choose i j k hijk using hs
  let a := fun s : Sym (Fin d) 3 ↦ (v (i s),v (j s),v (k s))
  refine ⟨Set.range a,Set.finite_range _,?_,fun C h ↦ C.extend b ?_⟩
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin]
    exact le_refl _
  intro l m n
  let s : Sym (Fin d) 3 := Sym.mk {l,m,n} (by simp)
  have he : ({v l,v m,v n} : Multiset V) = {v (i s),v (j s),v (k s)} := by
    have he' : ({l,m,n} : Multiset (Fin d)) = {i s,j s,k s} := hijk s
    simpa using congrArg (Multiset.map v) he'
  exact (C.unordered he).trans (h _ (Set.mem_range_self s))

end FiniteHilbert.Terminal.Cubic
