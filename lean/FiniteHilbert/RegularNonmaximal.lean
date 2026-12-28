import FiniteHilbert.NoncyclicRegular

/-! Nonmaximal regular classes have one fewer possible root than the maximal family. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {P : Blocks ℂ → Prop} {s : ℕ}

def nonmaximal (n : ℕ) := {x : Classes [1,n,2] | x ∉ SingularPencil.locus n ∧ ¬ IsMax x}

theorem nonmaximal_eq (n : ℕ) :
    nonmaximal n = realizeSet n (fun L ↦ ¬ maxCondition n L) := by
  ext x
  constructor
  · rintro ⟨hx,hm⟩
    obtain ⟨L,hl⟩ := (Segre.regular_iff x).mp hx
    exact ⟨L,hl,mt (Compression.maximal_record hl).mpr hm⟩
  rintro ⟨_,hx,hm⟩
  exact ⟨hx.regular,mt (Compression.maximal_record hx).mp hm⟩

theorem nonmaximal_stable (n : ℕ) : StableLabels (fun L ↦ ¬ maxCondition n L) := by
  intro L h f hf hm
  obtain ⟨g,hg,he⟩ := reverse_relabel hf
  exact h (he ▸ max_stable n _ hm g hg)

theorem nonmaximal_peak (hn : 2 ≤ n) :
    PeakSupport n (fun L ↦ ¬ maxCondition n L) (n-1) := by
  constructor
  · by_cases h : n = 2
    · subst n
      obtain ⟨L,hx,_,he⟩ := realize_support hn (by decide : 0 < 1) (by decide)
      exact ⟨L,hx,fun hm ↦ (by have := hm.2; omega),he⟩
    obtain ⟨L,hx,ht,he⟩ := realize_noncyclic (show 2 ≤ n-1 by omega) (by omega : n-1 < n)
    exact ⟨L,hx,fun hm ↦ ht hm.1,he⟩
  intro L x hx hm
  have he : (rootsOf L).card ≠ n :=
    fun e ↦ hm ((Compression.maximal_record hx).mp (maximal_simple hx e))
  have := (support_range hx).2
  omega

theorem nonmaximal_constructible (n : ℕ) : Moduli.Constructible (nonmaximal n) :=
  (nonmaximal_eq n).symm ▸ realize_constructible n (nonmaximal_stable n)

theorem nonmaximal_dimension (hn : 2 ≤ n) :
    affineDim (code '' nonmaximal n) = natDim (n-4) := by
  rw [nonmaximal_eq]
  exact family_dimension (nonmaximal_stable n) (nonmaximal_peak hn)

theorem nonmaximal_spectrum (hn : 2 ≤ n) (k : Subfield ℂ) (r : ℕ) :
    (∃ x ∈ nonmaximal n, count k x = r) ↔ r ≤ n-4 ∧ Available k r := by
  rw [nonmaximal_eq]
  exact family_spectrum (nonmaximal_stable n) (nonmaximal_peak hn) k r

end FiniteHilbert.Segre.Determinants
