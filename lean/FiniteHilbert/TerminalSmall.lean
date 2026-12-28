import FiniteHilbert.TerminalBinaryModality
import HilbertModality.NetExtension
import HilbertModality.CubicHyperplane
import HilbertModality.PencilFourUpper

/-!
# The three remaining upper estimates at equality

The strict cases follow from the finite orders. For binary forms the
orbit argument works for every last-layer size. This leaves just the
ternary net, quaternary pencil and plane cubic.
-/

open HilbertModality
namespace FiniteHilbert.Terminal

variable {n d q r : ℕ}

theorem strict_upper (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hs : q+r = monomialCount n d) (hp : q*r < n^2) :
    ModalityAtMost (profile n d q) (r*q + 1 - n^2) := by
  rw [mul_comm r q,Nat.sub_eq_zero_of_le hp]
  exact ((shape hn hd hq hs).zero_iff.mpr
    (by rw [last_size,emb _ _ hd,mul_comm]; exact hp)).2

theorem rank_upper (hn : 2 ≤ n) (hs : 1+r = monomialCount n 2) :
    ModalityAtMost (profile n 2 1) (r*1 + 1 - n^2) := by
  have he := Rows.quad_twice n
  rw [← hs,mul_add,← sq,mul_one] at he
  exact strict_upper (by omega) (by decide) (by decide) hs (by nlinarith)

theorem sorted_upper (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q) (ho : q ≤ r)
    (hs : q+r = monomialCount n d) (hp : q*r ≤ n^2) :
    ModalityAtMost (profile n d q) (r*q + 1 - n^2) := by
  have ht := two_letters hn hq (hq.trans_le ho) hs
  by_cases hn2 : n = 2
  · subst n
    have hm := (shape hn hd hq hs).binary_modality (emb _ _ hd)
    rw [last_size,show r*q-3 = r*q+1-2^2 by omega] at hm
    exact hm.2
  rcases hd.eq_or_lt with h|h
  · subst d
    rcases small_quadratic ht hq ho hs hp with
      rfl|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact rank_upper ht hs
    · exact strict_upper hn (by decide) hq hs (by decide)
    · exact Ternary.Net.Extension.short
    exact Pencil4.upper
  rcases small_higher ht h hq ho hs hp with
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals first | contradiction | exact PlaneCubic.one

end FiniteHilbert.Terminal
