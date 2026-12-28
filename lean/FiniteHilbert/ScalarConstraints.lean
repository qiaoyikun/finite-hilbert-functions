import FiniteHilbert.CommonRealization
import FiniteHilbert.LongScalarSources

/-! To prescribe outgoing scalar labels, remove the degree of
the polynomial and require the remaining labels as multiplicities. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Common
open scoped Classical ENat
open BinaryForms BinaryForms.Common
variable {n e r l s j : ℕ} {u v : Vec r} {J : Finset ℕ}

def Labels (n : ℕ) (J : Finset ℕ) := ∀ j ∈ J, 0 < j ∧ j ≤ n
def limit (r : ℕ) (J : Finset ℕ) := capacity r (J.erase r)
def Possible (r : ℕ) (J : Finset ℕ) :=
  demand (J.erase r) ≤ r ∧ 2 ≤ limit r J

theorem weights_iff : Weights u (J.erase r) ↔ J ⊆ exponents u := by
  constructor
  · intro h j hj
    rw [mem_exponents]
    exact or_iff_not_imp_left.mpr fun hn ↦ h j (Finset.mem_erase.mpr ⟨hn,hj⟩)
  intro h j hj
  obtain ⟨hn,hj'⟩ := Finset.mem_erase.mp hj
  exact (mem_exponents.mp (h hj')).resolve_left hn

theorem two_iff : 2 ≤ distinct u ↔ ¬ Constant u := by
  by_cases hr : 0 < r
  · rw [constant_iff hr]
    have := distinct_pos hr u
    omega
  have := distinct_le u
  exact iff_of_false (by omega) fun h ↦ hr (positive h)

theorem possible (hv : Labels n J) :
    Possible r J ↔ ∃ u : Vec r, 2 ≤ distinct u ∧ J ⊆ exponents u ∧
      distinct u = limit r J := by
  constructor
  · rintro ⟨hw,hl⟩
    obtain ⟨v,hm,he'⟩ := realize_weights
      (fun j hj ↦ (hv j (Finset.mem_of_mem_erase hj)).1) hw
    exact ⟨v,hl.trans_eq he'.symm,weights_iff.mp hm,he'⟩
  rintro ⟨v,hs,hj,he'⟩
  exact ⟨(weights_iff.mpr hj).support_bound.1,hs.trans_eq he'⟩

theorem le_limit (hs : 2 ≤ distinct u) (hj : J ⊆ exponents u) :
    Possible r J ∧ distinct u ≤ limit r J := by
  obtain ⟨hw,hb⟩ := (weights_iff.mpr hj).support_bound
  exact ⟨⟨hw,hs.trans hb⟩,hb⟩

theorem degree_bound (hv : Labels n J) (h : Possible r J) (hj : j ∈ J) : j ≤ r := by
  obtain ⟨u,hs,h',_⟩ := (possible hv).mp h
  exact (exponent_bounds (positive (two_iff.mp hs)) (h' hj)).2

theorem highest (hv : Labels n J) (hr : Possible r J) (hl : Possible l J)
    (hr' : r ∈ J) (hl' : l ∈ J) : r = l :=
  le_antisymm (degree_bound hv hl hr') (degree_bound hv hr hl')

theorem unmarked (hr : Possible r J) (hl : Possible l J)
    (hr' : r ∉ J) (hl' : l ∉ J) (heq : limit r J = limit l J) : r = l := by
  simp only [Possible,limit,capacity,Finset.erase_eq_of_notMem hr',
    Finset.erase_eq_of_notMem hl'] at hr hl heq
  omega

end FiniteHilbert.LongScalar.Common
