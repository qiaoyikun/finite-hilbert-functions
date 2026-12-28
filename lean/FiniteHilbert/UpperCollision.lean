import FiniteHilbert.PolarCollisionOrder

/-! Only upper-half orders at images of the source labels need be checked. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}
open Deformation
open SymSq.Minors
open scoped ENat

def UpperBounds (A B : Projection n 2) (L : Blocks ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ a ∈ rootsOf L, ∀ k ≤ n, n ≤ 2*k →
    ∑ b ∈ cluster L f (f a), orderAt A b k ≤ orderAt B (f a) k

theorem UpperBounds.all (hu : UpperBounds A B L f) (t : ℂ) (hk : k ≤ n) (hn : n ≤ 2*k) :
    ∑ b ∈ cluster L f t, orderAt A b k ≤ orderAt B t k := by
  by_cases ht : (cluster L f t).Nonempty
  · obtain ⟨a,ha⟩ := ht
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp ha
    subst t
    exact hu a hs k hk hn
  simp [Finset.not_nonempty_iff_eq_empty.mp ht]

theorem upper_bounds_iff (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M) :
    UpperBounds A B L f ↔ Bounds A B L f := by
  refine ⟨?_,fun hb a _ k hk _ ↦ hb (f a) k hk⟩
  intro hu
  obtain ⟨rows,hr,he⟩ := ranked_exists hl.pos
  apply (hr.bounds_iff he h g hl hm f).mpr
  intro t j
  cases j with
  | zero => simp
  | succ j =>
    rw [hm.eqn,← ENat.coe_le_coe,minimum_formula g t (Nat.succ_pos j)]
    simp only [upperMinimum,le_iInf_iff]
    intro k hk hn
    have hle := hu.all t hk hn
    rw [hr.sum_orders he h hl f t hk] at hle
    rw [← coe_orderAt g t hk,← Nat.cast_add,ENat.coe_le_coe]
    exact ((hr.merge f).cut_le (n-k) t (j+1)).trans (Nat.add_le_add_left hle _)

end FiniteHilbert.Segre.Collision
