import FiniteHilbert.JordanProbes

/-!
# Counting the necessary evaluations over all unordered pairs
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {P Q : Bilin V} {a b : ℂ} {x y : V}

variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {p q : X →ₗ[ℂ] Bilin V} {m n : ℕ}

variable {U : Submodule ℂ V} {h : Stable A U} (F : Family h)

def width [LinearOrder F.I] (i j : F.I) : ℕ :=
  if i < j then fee (F.block i) (F.block j)
  else if i = j ∧ (F.block i).root = 0 then (F.block i).len else 0

theorem width_add [LinearOrder F.I] (i j : F.I) :
    width F i j + width F j i = fee (F.block i) (F.block j) := by
  rcases lt_trichotomy i j with h|h|h
  · simp [width,h,not_lt_of_ge h.le,h.ne.symm]
  · subst j
    by_cases he : (F.block i).root = 0
    · simp [width,fee,he,two_mul]
    have hn : (F.block i).root + (F.block i).root ≠ 0 :=
      fun h ↦ he (by linear_combination h/2)
    simp [width,he,fee,hn]
  simp [width,h,not_lt_of_ge h.le,h.ne.symm,fee_comm (F.block i) (F.block j)]

theorem width_total [LinearOrder F.I] :
    2*(∑ i, ∑ j, width F i j) = cost F := by
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ width_add F i j

variable (E : ∀ z, System A (p z) (q z))
include E

theorem ordered_tests [LinearOrder F.I] (i j : F.I) (he : i ≤ j) :
    Tests A p q (F.block i).root (F.gen i) (F.gen j) (width F i j) := by
  rcases lt_or_eq_of_le he with e|e
  · rw [width,if_pos e]
    exact tests_off E (m := (F.block i).len) (n := (F.block j).len)
      (a := (F.block i).root) (b := (F.block j).root) (F.killed i) (F.killed j)
  subst j
  have hm : term A (F.block i).root (F.gen i) (F.block i).len = 0 := F.killed i
  by_cases hu : (F.block i).root = 0
  · simp only [width,lt_self_iff_false,if_false,hu,and_self,if_true]
    rw [hu] at hm
    exact tests_diagonal E hm
  have hn : (F.block i).root + (F.block i).root ≠ 0 :=
    fun h ↦ hu (by linear_combination h/2)
  simp only [width,lt_self_iff_false,if_false,hu,and_false]
  exact tests_zero E hn hm hm

theorem upper_tests [LinearOrder F.I] (i j : F.I) :
    ∃ r : ℕ → Dual ℂ X, ∀ z, (∀ k < width F i j, r k z = 0) → i ≤ j →
      F.gen j ∈ row A (p z) (q z) (F.block i).root (F.gen i) := by
  by_cases h : i ≤ j
  · obtain ⟨r,hr⟩ := ordered_tests F E i j h
    exact ⟨r,fun z hz _ ↦ hr z hz⟩
  exact ⟨fun _ ↦ 0,fun _ _ he ↦ False.elim (h he)⟩

theorem dimension {h : Stable A ⊤} (G : Family h) (hz : ∀ z, (∀ x y, p z x y = 0) → z = 0) :
    2*finrank ℂ X ≤ cost G := by
  letI := LinearOrder.lift' (Fintype.equivFin G.I) (Fintype.equivFin G.I).injective
  choose r hr using upper_tests G E
  let J := (i : G.I) × (j : G.I) × Fin (width G i j)
  let e : X →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun z t ↦ r t.1 t.2.1 t.2.2 z
      map_add' := fun u v ↦ funext fun t ↦ map_add _ u v
      map_smul' := fun a v ↦ funext fun t ↦ map_smul _ a v }
  have hi : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z he
    have hh (i j : G.I) := hr i j z (fun k hk ↦ congrFun he ⟨i,j,k,hk⟩)
    apply hz z
    apply (E z).rows_determine G
    intro i j
    rcases le_total i j with h|h
    · exact hh i j h
    exact (E z).reverse_row (hh j i h) _
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [← width_total G]
  apply Nat.mul_le_mul_left
  simpa only [J,Module.finrank_pi,Fintype.card_sigma,Fintype.card_fin] using hd

end FiniteHilbert.Terminal.Quadrics.Strings
