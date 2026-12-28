import FiniteHilbert.BinaryOrder
import FiniteHilbert.RootMatching

/-!
# Specialization and strict comparison by multiplicities
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

variable {u v : Vec (deg L)}

theorem deg_pos (L : HF) : 0 < deg L := by simp [deg,lastDegree,two]

theorem invariants (e : algebra h u = algebra h v) :
    distinct u = distinct v ∧ sizes u = sizes v := by
  obtain ⟨σ,hσ⟩ := (algebra_eq h).mp e
  exact ⟨(images.distinct_eq hσ).symm.trans (distinct_perm v σ),
    (images.sizes_eq hσ).symm.trans (sizes_perm v σ)⟩

theorem le_counts : algebra h v ≤ algebra h u ↔
    algebra h u = algebra h v ∨ distinct v = 1 ∨ distinct v = 2 ∧ Overlap u v := by
  rw [algebra_le h,constant_iff (deg_pos L)]
  constructor
  · rintro (he|hc|⟨σ,hσ⟩)
    · exact .inl he
    · exact .inr (.inl hc)
    right
    by_cases hc : distinct v = 1
    · exact .inl hc
    right
    have hn : ¬Constant (v ∘ σ) := by
      rw [constant_iff (deg_pos L),distinct_perm]
      exact hc
    simpa only [distinct_perm,Overlap,sizes_perm] using split_counts hn hσ
  rintro (he|hc|⟨hv,ho⟩)
  · exact .inl he
  · exact .inr (.inl hc)
  exact .inr (.inr (split_of_overlap hv ho))

theorem one_eq (hu : distinct u = 1) (hv : distinct v = 1) :
    algebra h u = algebra h v :=
  le_antisymm ((le_counts h).mpr (.inr (.inl hu))) ((le_counts h).mpr (.inr (.inl hv)))

theorem two_eq (hu : distinct u = 2) (hv : distinct v = 2) :
    algebra h u = algebra h v ↔ Overlap u v := by
  constructor
  · intro he
    rw [Overlap,← (invariants h he).2]
    let i : Fin (deg L) := ⟨0,deg_pos L⟩
    have hi : minor u i ∈ sizes u := mem_sizes.mpr ⟨i,rfl⟩
    exact ⟨_,hi,hi⟩
  intro ho
  exact le_antisymm ((le_counts h).mpr (.inr (.inr ⟨hu,ho.symm⟩)))
    ((le_counts h).mpr (.inr (.inr ⟨hv,ho⟩)))

theorem lt_counts : algebra h v < algebra h u ↔
    (distinct v = 1 ∧ 2 ≤ distinct u) ∨
    (distinct v = 2 ∧ 3 ≤ distinct u ∧ Overlap u v) := by
  constructor
  · intro hl
    have hu := distinct_pos (deg_pos L) u
    rcases (le_counts h).mp hl.le with he|hv|⟨hv,ho⟩
    · exact (hl.ne' he).elim
    · have hn : distinct u ≠ 1 := fun he ↦ hl.ne' (one_eq h he hv)
      exact .inl ⟨hv,by omega⟩
    have hn : distinct u ≠ 2 := fun he ↦ hl.ne' ((two_eq h he hv).mpr ho)
    have hm : distinct u ≠ 1 := fun he ↦ hl.not_ge ((le_counts h).mpr (.inr (.inl he)))
    exact .inr ⟨hv,by omega,ho⟩
  rintro (⟨hv,hu⟩|⟨hv,hu,ho⟩)
  · refine lt_of_le_of_ne ((le_counts h).mpr (.inr (.inl hv))) fun e ↦ ?_
    have := (invariants h e).1
    omega
  refine lt_of_le_of_ne ((le_counts h).mpr (.inr (.inr ⟨hv,ho⟩))) fun e ↦ ?_
  have := (invariants h e).1
  omega

theorem level_strict (hl : algebra h v < algebra h u) :
    min 3 (distinct v) < min 3 (distinct u) := by
  rcases (lt_counts h).mp hl with ⟨hv,hu⟩|⟨hv,hu,_⟩ <;> omega

end FiniteHilbert.BinaryForms
