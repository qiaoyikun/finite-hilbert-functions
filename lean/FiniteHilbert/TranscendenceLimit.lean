import FiniteHilbert.ComplexAut

/-!
# How many parameters are available over a subfield of ℂ?

A finite parameter set can be extended by a transcendental number
precisely when its rank is strictly below the transcendence degree of
ℂ. In this case the number can avoid any prescribed finite set.
-/

noncomputable section
open AlgebraicIndependent Cardinal
open scoped ENat
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {B : Set ℂ} {m n : ℕ}

/-- The ambient field has room for n independent parameters over k. -/
def Available (k : Subfield ℂ) (n : ℕ) : Prop := (n : Cardinal) ≤ Algebra.trdeg k ℂ

theorem Available.mono (h : Available k n) (hm : m ≤ n) : Available k m :=
  (Nat.cast_le.mpr hm).trans h

@[simp] theorem available_zero (k : Subfield ℂ) : Available k 0 := by
  simp [Available]

theorem available_countable (k : Subfield ℂ) [Countable k] (n : ℕ) : Available k n := by
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis k ℂ
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hT (mk_le_aleph0_iff.mpr inferInstance) aleph0_lt_mk
  rw [Available,← hT.cardinalMk_eq_trdeg,← he]
  exact (nat_lt_aleph0 n).le.trans (aleph0_le_mk ℂ)

theorem available_iff : Available k n ↔ (n : ℕ∞) ≤ (matroid k ℂ).eRank := by
  rw [Available,← Cardinal.natCast_le_toENat_iff,← matroid_cRank_eq, Matroid.toENat_cRank_eq]

theorem trSize_cast (k : Subfield ℂ) (hB : B.Finite) :
    (trSize k B : ℕ∞) = (matroid k ℂ).eRk B :=
  ENat.coe_toNat (((matroid k ℂ).eRk_le_encard B).trans_lt hB.encard_lt_top).ne

theorem trSize_available (k : Subfield ℂ) (hB : B.Finite) : Available k (trSize k B) := by
  rw [available_iff,trSize_cast k hB]
  exact Matroid.eRk_le_eRank _ _

theorem available_succ_iff (hB : B.Finite) :
    Available k (trSize k B + 1) ↔ ∃ z, z ∉ fieldOf k B := by
  constructor
  · intro h
    by_contra! he
    have hc : (matroid k ℂ).E ⊆ (matroid k ℂ).closure B := by
      rw [← fieldOf_eq]
      exact fun x _ ↦ he x
    have hd := (matroid k ℂ).eRk_mono hc
    rw [Matroid.eRk_ground, Matroid.eRk_closure_eq, ← trSize_cast k hB] at hd
    have hle := (available_iff.mp h).trans hd
    exact Nat.not_succ_le_self _ (Nat.cast_le.mp hle)
  rintro ⟨z,hz⟩
  rw [← trSize_insert_new k hB hz]
  exact trSize_available k (hB.insert z)

theorem Available.avoid (hB : B.Finite) (ha : Available k (trSize k B + 1))
    {T : Set ℂ} (hT : T.Finite) : ∃ z ∉ T, z ∉ fieldOf k B := by
  obtain ⟨z,hz⟩ := (available_succ_iff hB).mp ha
  obtain ⟨e⟩ := complement_equiv hz
  have hi := Set.infinite_coe_iff.mp (e.infinite_iff.mp inferInstance)
  obtain ⟨y,hy,ht⟩ := hi.exists_notMem_finite hT
  exact ⟨y,ht,hy⟩

end FiniteHilbert.Parameters
