import FiniteHilbert.LongScalarPadding
import FiniteHilbert.LongScalarNormalized
import FiniteHilbert.LongScalarList

/-! The possible nonzero limits in the polynomial chart. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

open scoped Classical
open Polynomial

def exponents (u : Vec r) : Finset ℕ := insert r (Finset.univ.image (mult u))

theorem mem_exponents {j : ℕ} :
    j ∈ exponents u ↔ j = r ∨ ∃ i, mult u i = j := by simp [exponents]

theorem exponent_bounds (hr : 0 < r) {j : ℕ} (hj : j ∈ exponents u) : 0 < j ∧ j ≤ r := by
  rcases mem_exponents.mp hj with rfl|⟨i,rfl⟩
  · exact ⟨hr,le_rfl⟩
  exact ⟨mult_pos u i,mult_le u i⟩

theorem single_exponent (hc : Constant u) : exponents u = {r} := by
  ext j
  rw [mem_exponents,Finset.mem_singleton]
  have hm (i) : mult u i = r := by
    simp [mult,BinaryForms.block,hc _ i]
  exact ⟨fun h ↦ h.elim id fun ⟨i,hi⟩ ↦ hi.symm.trans (hm i),Or.inl⟩

def monoClass (hd : 2 ≤ d) (he : d ≤ e) (j : ℕ) :=
  algebra hd he (0 : Vec j)

theorem mono_polynomial (hd : 2 ≤ d) (he : d ≤ e) (j : ℕ) :
    monoClass hd he j = atPolynomial hd he (Polynomial.X^j) := by
  simp [monoClass,algebra,split]

theorem shift_off (hd : 2 ≤ d) (hl : d < e)
    {a : Classes (hilbert d e)} (hn : a ≠ origin hd hl.le) :
    ∃ p : ℂ[X], p.natDegree ≤ d-2 ∧ p.eval 0 ≠ 0 ∧ atPolynomial hd hl.le p = a := by
  rcases normal hd hl a with he|⟨r,hr,u,rfl⟩
  · exact (hn he).elim
  obtain ⟨b,hb⟩ := (Set.finite_range u).exists_notMem
  let v : Vec r := fun i ↦ -b+u i
  refine ⟨split v,by simpa using hr,?_,?_⟩
  · rw [split_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    intro he
    apply hb
    exact ⟨i,by dsimp [v] at he; linear_combination -he⟩
  exact ((algebra_eq hd hl hr).mpr ⟨-b,1,Equiv.refl _,one_ne_zero,
    fun i ↦ by simp [v]⟩).symm

theorem sample_targets (hd : 2 ≤ d) (hl : d < e) (hr : r ≤ d-2)
    {p : ℂ[X]} (hp : p.natDegree ≤ d-2) (hn : p.eval 0 ≠ 0)
    (h : SampleLimit (moves u) (normalize p)) :
    atPolynomial hd hl.le p = algebra hd hl.le u ∨
    atPolynomial hd hl.le p = monoClass hd hl.le 0 ∨
    ∃ j ∈ exponents u, atPolynomial hd hl.le p = monoClass hd hl.le j := by
  obtain ⟨l,v,hv⟩ := normalized_product hn
  rw [← hv] at h
  obtain ⟨w,hw,he⟩ := lift_samples h
  have hh := he.trans hv
  have hm (j : ℕ) (hj : j ≤ r) {b : ℂ} (hb : b ≠ 0)
      (hf : ∀ z, samples w z = (1+b*z)^j) :
      atPolynomial hd hl.le p = monoClass hd hl.le j :=
    (atPolynomial_eq hd hl hp (by simpa using hj.trans hr)).mpr
      (affine_of_power hn hb (fun z ↦ (congrFun hh z).symm.trans (hf z)))
  rcases ordered_cases hw with h|rfl|⟨b,hb,rfl⟩|⟨i,b,hb,rfl⟩
  · exact .inl ((atPolynomial_eq hd hl hp (by simpa using hr)).mpr (affine_of_move hn h hh))
  · exact .inr (.inl (hm 0 (Nat.zero_le _) one_ne_zero (by simp [samples])))
  · exact .inr (.inr ⟨r,mem_exponents.mpr (.inl rfl),hm _ le_rfl hb (by simp [samples])⟩)
  exact .inr (.inr ⟨mult u i,mem_exponents.mpr (.inr ⟨i,rfl⟩),
    hm _ (mult_le u i) hb (samples_block u i b)⟩)

end FiniteHilbert.LongScalar
