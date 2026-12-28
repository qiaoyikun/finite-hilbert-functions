import FiniteHilbert.BinaryCounts
import FiniteHilbert.RootRepresentatives

/-!
# The covers of the binary diagram
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

variable {u v : Vec (deg L)}

theorem size_valid (hu : 2 ≤ distinct u) {k} (hk : k ∈ sizes u) : Valid (deg L) k := by
  obtain ⟨i,rfl⟩ := mem_sizes.mp hk
  exact minor_bounds (fun hc ↦ by
    have := (constant_iff (deg_pos L)).mp hc
    omega) _

theorem exists_size (u : Vec (deg L)) : ∃ k, k ∈ sizes u :=
  ⟨_,mem_sizes.mpr ⟨⟨0,deg_pos L⟩,rfl⟩⟩

theorem overlap_pair {k} (hk : Valid (deg L) k) :
    Overlap u (pair (deg L) k) ↔ k ∈ sizes u := by
  simp [Overlap,pair_sizes_eq hk]

theorem covers : algebra h v ⋖ algebra h u ↔
    (distinct u = 2 ∧ distinct v = 1) ∨
    (3 ≤ distinct u ∧ distinct v = 2 ∧ Overlap u v) := by
  constructor
  · intro hc
    rcases (lt_counts h).mp hc.lt with ⟨hv,hu⟩|⟨hv,hu,ho⟩
    · left
      refine ⟨?_,hv⟩
      by_contra hn
      obtain ⟨k,hk⟩ := exists_size u
      have ha := size_valid hu hk
      have hb := pair_count ha
      exact hc.2 (c := algebra h (pair _ k)) ((lt_counts h).mpr (.inl ⟨hv,hb.ge⟩))
        ((lt_counts h).mpr (.inr ⟨hb,by omega,(overlap_pair ha).mpr hk⟩))
    exact .inr ⟨hu,hv,ho⟩
  intro he
  constructor
  · apply (lt_counts h).mpr
    rcases he with ⟨hu,hv⟩|⟨hu,hv,ho⟩
    · exact .inl ⟨hv,hu.ge⟩
    exact .inr ⟨hv,hu,ho⟩
  intro a ha hb
  obtain ⟨w,rfl⟩ := algebra_surjective h a
  have := level_strict h ha
  have := level_strict h hb
  rcases he with ⟨hu,hv⟩|⟨hu,hv,_⟩ <;> omega

def P := algebra h (pure (deg L))

def B (k : ℕ) := algebra h (pair (deg L) k)

theorem pure_iff : algebra h u = P h ↔ distinct u = 1 :=
  ⟨fun he ↦ (invariants h he).1.trans (pure_count (deg_pos L)),
    fun hu ↦ one_eq h hu (pure_count (deg_pos L))⟩

theorem pair_iff {k} (hk : Valid (deg L) k) :
    algebra h u = B h k ↔ distinct u = 2 ∧ k ∈ sizes u := by
  constructor
  · intro he
    have hu := (invariants h he).1.trans (pair_count hk)
    exact ⟨hu,(overlap_pair hk).mp ((two_eq h hu (pair_count hk)).mp he)⟩
  rintro ⟨hu,ho⟩
  exact (two_eq h hu (pair_count hk)).mpr ((overlap_pair hk).mpr ho)

theorem pair_eq {j k} (hj : Valid (deg L) j) (hk : Valid (deg L) k) :
    B h j = B h k ↔ j = k := by
  rw [B,pair_iff h hk,pair_count hj,pair_sizes_eq hj,Finset.mem_singleton]
  exact ⟨fun e ↦ e.2.symm,fun e ↦ ⟨rfl,e.symm⟩⟩

theorem pure_cover : P h ⋖ algebra h u ↔ distinct u = 2 := by
  simp [P,covers,pure_count (deg_pos L)]

theorem pair_cover {k} (hk : Valid (deg L) k) :
    B h k ⋖ algebra h u ↔ 3 ≤ distinct u ∧ ∃ i, mult u i = k ∨ mult u i = deg L-k := by
  simp [B,covers,pair_count hk,overlap_pair hk,size_iff hk.2]

end FiniteHilbert.BinaryForms
