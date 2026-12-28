import FiniteHilbert.CodeDimension
import FiniteHilbert.AlgebraicPoints

/-!
# Counting classes by transcendence degree of definition

Every attained positive level has size continuum. On an infinite
constructible family stable over k, the zero level has size |k|.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {B : Set ℂ} {S : Set (Classes H)} {r j : ℕ}

/-- The classes with exactly r parameters on the j-th stratum. -/
def level (k : Subfield ℂ) (H : HF) (j r : ℕ) : Set (Classes H) :=
  {a ∈ Moduli.stratum H j | count k a = r}

theorem FixedFamily.zero_equiv (h : FixedFamily k B S) (hb : B ⊆ fieldOf k ∅)
    (hc : Moduli.Constructible S) (hi : S.Infinite) :
    Nonempty (↥{a ∈ S | count k a = 0} ≃ k) := by
  obtain ⟨e⟩ := h.code_stable.zero_equiv hb (code_constructible_iff.mpr hc)
    (hi.image code_injective.injOn)
  exact ⟨(rankEquiv code_injective (code_rank k) S 0).trans e⟩

theorem FixedFamily.positive_equiv (h : FixedFamily k ∅ S) (hr : 0 < r)
    (hn : ∃ a ∈ S, count k a = r) :
    Nonempty (↥{a ∈ S | count k a = r} ≃ ℂ) := by
  obtain ⟨e⟩ := h.code_stable.positive_equiv hr (by simpa only
    [Set.exists_mem_image,code_rank] using hn)
  exact ⟨(rankEquiv code_injective (code_rank k) S r).trans e⟩

theorem stratum_continuum_over (k : Subfield ℂ) (hr : 0 < r)
    (hd : natDim (j+r) ≤ lawDim (Xstratum H j)) (ha : Available k r) :
    Nonempty (level k H j r ≃ ℂ) :=
  (fixed_stratum k H j).positive_equiv hr ((stratum_over k H j r).mp ⟨hd,ha⟩)

theorem stratum_continuum (k : Subfield ℂ) [Countable k] (hr : 0 < r)
    (hd : natDim (j+r) ≤ lawDim (Xstratum H j)) :
    Nonempty (level k H j r ≃ ℂ) :=
  stratum_continuum_over k hr hd (available_countable k r)

theorem finite_stratum (k : Subfield ℂ) (hf : (Moduli.stratum H j).Finite) (a : Classes H)
    (ha : a ∈ Moduli.stratum H j) : count k a = 0 := by
  by_contra hz
  obtain ⟨e⟩ := (fixed_stratum k H j).positive_equiv (Nat.pos_of_ne_zero hz) ⟨a,ha,rfl⟩
  have hs : {b ∈ Moduli.stratum H j | count k b = count k a}.Finite := hf.subset fun _ h ↦ h.1
  letI := hs.to_subtype
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ) (Finite.of_equiv _ e)

theorem stratum_algebraic_over (k : Subfield ℂ)
    (hd : natDim (j+1) ≤ lawDim (Xstratum H j)) :
    Nonempty (level k H j 0 ≃ k) := by
  apply (fixed_stratum k H j).zero_equiv (Set.empty_subset _) (Moduli.constructible_stratum H j)
  intro hf
  have h := ((code_stratum_iff H j 1).mpr hd).trans (affineDim_le_zero_of_finite (hf.image code))
  exact Nat.not_succ_le_zero 0 (natDim_le_natDim.mp h)

theorem stratum_algebraic (k : Subfield ℂ) [Countable k]
    (hd : natDim (j+1) ≤ lawDim (Xstratum H j)) :
    Nonempty (level k H j 0 ≃ ℕ) := by
  obtain ⟨e⟩ := stratum_algebraic_over k hd
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

end FiniteHilbert.Parameters
