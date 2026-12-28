import FiniteHilbert.OrderDescent
import FiniteHilbert.MarkedCounting
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! The projective stabilizer can identify different points. The number
of distinct points giving a marked class is constant on each field orbit. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

variable {P : ℕ → Prop}

def pointCount (u : Vec d) (P : ℕ → Prop) (z : Vec (d+1)) :=
  ((Marked.marks u P).filter fun x ↦ external u x = z).card

namespace Change
variable (M : Change u σ)

theorem mark (i : Fin d) : Marked.vector u (M.perm i) = σ ∘ Marked.vector u i := by
  have he := M.external_eq (M.bot_ne i)
  rw [M.move_at] at he
  exact he

theorem weight (i : Fin d) : mult u (M.perm i) = mult u i :=
  (Marked.same_mult ((M.mark i).trans (Marked.vector_map σ u i).symm)).trans
    (Marked.mult_map σ u i)

theorem inj_on_marks (P : ℕ → Prop) : Set.InjOn M.move ↑(Marked.marks u P) := by
  intro x hx y hy he
  obtain ⟨i,_,rfl⟩ := Marked.mem_marks.mp hx
  obtain ⟨j,_,rfl⟩ := Marked.mem_marks.mp hy
  have hh := M.move_diff (M.bot_ne i) (M.bot_ne j)
  rw [he,sub_self,zero_mul] at hh
  exact sub_eq_zero.mp (σ.map_eq_zero_iff.mp
    ((mul_eq_zero.mp hh.symm).resolve_left M.det_ne))

include M in
theorem points (P : ℕ → Prop) (z : Vec (d+1)) :
    pointCount u P z = pointCount u P (σ ∘ z) := by
  apply Finset.card_bij (fun x _ ↦ M.move x)
  · intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := Marked.mem_marks.mp hx
    exact Finset.mem_filter.mpr ⟨Marked.mem_marks.mpr
      ⟨_,(M.weight i).symm ▸ hi,(M.move_at i).symm⟩, (M.external_eq (M.bot_ne i)).trans
        (congrArg (σ ∘ ·) he)⟩
  · exact fun _ hx _ hy ↦ M.inj_on_marks P (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1
  intro y hy
  obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
  obtain ⟨j,hj,rfl⟩ := Marked.mem_marks.mp hy
  obtain ⟨i,rfl⟩ := M.perm.surjective j
  refine ⟨u i,Finset.mem_filter.mpr ⟨Marked.mem_marks.mpr
    ⟨i,(M.weight i) ▸ hj,rfl⟩,?_⟩,M.move_at i⟩
  rw [← M.move_at,M.external_eq (M.bot_ne i)] at he
  exact funext fun a ↦ σ.injective (congrFun he a)

end Change

theorem pointCount_sum (u : Vec d) (P : ℕ → Prop) :
    ∑ z ∈ Marked.vectors u P, pointCount u P z = (Marked.marks u P).card := by
  unfold pointCount
  rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_true_of_mem]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Marked.mem_marks.mp hx
  exact Marked.mem_vectors.mpr ⟨i,hi,rfl⟩

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
include hL

theorem marks (P : ℕ → Prop) : Family L u (Marked.vectors u P) := by
  constructor
  · intro z hz
    obtain ⟨i,_,he⟩ := Marked.mem_vectors.mp hz
    exact ⟨i,he⟩
  intro σ hs z hz
  obtain ⟨i,hi,rfl⟩ := Marked.mem_vectors.mp hz
  obtain ⟨M⟩ := change_of_fixes hL hs
  exact Marked.mem_vectors.mpr ⟨_,(M.weight i).symm ▸ hi,M.mark i⟩

theorem odd_points (P : ℕ → Prop) :
    Family L u ((Marked.vectors u P).filter fun z ↦ Odd (pointCount u P z)) := by
  constructor
  · exact fun z hz ↦ (marks hL P).occurs _ (Finset.mem_filter.mp hz).1
  intro σ hs z hz
  obtain ⟨hz,hc⟩ := Finset.mem_filter.mp hz
  obtain ⟨M⟩ := change_of_fixes hL hs
  exact Finset.mem_filter.mpr ⟨(marks hL P).stable σ hs z hz,M.points P z ▸ hc⟩

end FiniteHilbert.BinaryForms.Ordered
