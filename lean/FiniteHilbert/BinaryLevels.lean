import FiniteHilbert.BinaryHasse
import FiniteHilbert.Components

/-!
# Minimal and maximal binary algebras
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

variable {u v : Vec (deg L)}

theorem bottom : IsBot (P h) := by
  intro a
  obtain ⟨u,rfl⟩ := algebra_surjective h a
  exact (le_counts h).mpr (.inr (.inl (pure_count (deg_pos L))))

theorem minimal_iff (a : Classes (two L)) : IsMin a ↔ a = P h :=
  ⟨fun ha ↦ ha.eq_of_le (bottom h a) |>.symm,fun e ↦ e.symm ▸ (bottom h).isMin⟩

theorem closed_iff (a : Classes (two L)) : ClosedOrbit a ↔ a = P h :=
  (closedOrbit_iff a).trans (minimal_iff h a)

theorem pair_exists (hu : distinct u = 2) :
    ∃ k, Valid (deg L) k ∧ algebra h u = B h k := by
  obtain ⟨k,hk⟩ := exists_size u
  have ha := size_valid hu.ge hk
  exact ⟨k,ha,(pair_iff h ha).mpr ⟨hu,hk⟩⟩

theorem above_pair (hd : 3 ≤ deg L) {k} (hk : Valid (deg L) k) :
    B h k ⋖ algebra h (refinePair _ k) :=
  (pair_cover h hk).mpr ⟨refinePair_count hd hk,
    (size_iff hk.2).mp (refinePair_size hk)⟩

theorem maximal_iff : IsMax (algebra h u) ↔ min 3 (distinct u) = min 3 (deg L) := by
  rw [isMax_iff_forall_not_lt]
  constructor
  · intro hm
    have hp := distinct_pos (deg_pos L) u
    have hb := distinct_le u
    by_contra hn
    by_cases hu : distinct u = 1
    · have hk : Valid (deg L) 1 := by unfold Valid; omega
      rw [(pure_iff h).mpr hu] at hm
      exact hm _ ((pure_cover h).mpr (pair_count hk)).lt
    obtain ⟨k,hk,he⟩ := pair_exists h (u := u) (by omega)
    rw [he] at hm
    exact hm _ (above_pair h (by omega) hk).lt
  intro he a hl
  obtain ⟨w,rfl⟩ := algebra_surjective h a
  have := level_strict h hl
  have := distinct_le w
  omega

theorem maximal_three (hd : 3 ≤ deg L) :
    IsMax (algebra h u) ↔ 3 ≤ distinct u := by
  rw [maximal_iff]
  omega

def roots (a : Classes (two L)) := (algebra_surjective h a).choose

@[simp] theorem algebra_roots (a : Classes (two L)) : algebra h (roots h a) = a :=
  (algebra_surjective h a).choose_spec

def level (a : Classes (two L)) := min 3 (distinct (roots h a))

@[simp] theorem level_algebra (u : Vec (deg L)) :
    level h (algebra h u) = min 3 (distinct u) :=
  congrArg (min 3) (invariants h (algebra_roots h _)).1

theorem level_mono : StrictMono (level h) := by
  intro a b ha
  obtain ⟨u,rfl⟩ := algebra_surjective h a
  obtain ⟨v,rfl⟩ := algebra_surjective h b
  rw [level_algebra,level_algebra]
  exact level_strict h ha

end FiniteHilbert.BinaryForms
