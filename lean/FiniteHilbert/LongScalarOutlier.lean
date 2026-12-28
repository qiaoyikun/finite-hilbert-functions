import FiniteHilbert.LongScalarSources

/-! A block of size r−1 forces a unique affine configuration. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
open FiniteHilbert.Moduli FiniteHilbert.Presentation
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

theorem outlier (hr : r ≤ d-2) {i : Fin r} (hi : mult u i + 1 = r) :
    algebra hd hl.le u = algebra hd hl.le (pair r 1) := by
  have hh : (BinaryForms.block u i)ᶜ.card = 1 := by
    rw [Finset.card_compl,Fintype.card_fin,← mult]
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hh
  have hm (k) : u k ≠ u i ↔ k = j := by
    rw [ne_eq,← mem_block,← Finset.mem_compl,hj,Finset.mem_singleton]
  let z : Fin r := ⟨0,by omega⟩
  symm
  refine (algebra_eq hd hl hr).mpr ⟨u j,u i-u j,Equiv.swap z j,
    sub_ne_zero.mpr ((hm j).mpr rfl).symm,fun k ↦ ?_⟩
  by_cases he : k = z
  · subst k
    rw [Equiv.swap_apply_left]
    simp [pair,z]
  have hk : ¬k.val < 1 := by
    intro hn
    exact he (Fin.ext (show k.val = 0 by omega))
  have hn : Equiv.swap z j k ≠ j := fun h ↦ he ((Equiv.swap z j).injective
    (h.trans (Equiv.swap_apply_left z j).symm))
  have hu := not_ne_iff.mp (mt (hm _).mp hn)
  rw [hu,pair,if_neg hk,mul_one,add_sub_cancel]

theorem two_unique (hr : 2 ≤ d-2) {u : Vec 2} (hu : ¬Constant u) :
    algebra hd hl.le u = algebra hd hl.le (pair 2 1) := by
  exact outlier hd hl hr (i := 0) (by
    have := mult_pos u 0
    have := mult_lt hu 0
    omega)

theorem pair_second (hr : 2 ≤ r) : r-1 ∈ exponents (pair r 1) := by
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  have hh : BinaryForms.block (pair r 1) b = ({a} : Finset (Fin r))ᶜ := by
    ext j
    rw [mem_block,Finset.mem_compl,Finset.mem_singleton,Fin.ext_iff]
    simp [pair,b,a,Nat.lt_one_iff]
  apply mem_exponents.mpr
  exact .inr ⟨b,by rw [mult,hh,Finset.card_compl,Finset.card_singleton,Fintype.card_fin]⟩

end FiniteHilbert.LongScalar
