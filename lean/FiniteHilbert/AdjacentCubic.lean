import FiniteHilbert.CyclicRows

/-!
# The adjacent entry of an even row

Suppose the previous rows vanish and C(v,vᵢ,vᵢ)=0. At total
index i+1 the equation gives the successive multiples
1, -2, 3, -4, ... of C(v,vᵢ,vᵢ₊₁). If i is even the multiple
at the other endpoint is -(i+2), but symmetry gives the same value.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}
variable {v : V} {n : ℕ}

namespace Solution

variable (C : Solution A t)

theorem next_multiple (h : ∀ j < n, ∀ y, C.val v (chain A v j) y = 0)
    (hh : C.val v (chain A v n) (chain A v n) = 0)
    (a b : ℕ) (ha : a+b = n+1) :
    C.val (chain A v a) (chain A v b) (chain A v n) =
      (-1 : ℂ)^a * (a+1 : ℂ) * C.val v (chain A v n) (chain A v (n+1)) := by
  induction a generalizing b with
  | zero =>
    have hb : b = n+1 := by omega
    have hz : chain A v 0 = v := by simp [chain]
    rw [hz,hb,pow_zero,Nat.cast_zero,zero_add,one_mul,one_mul,C.last]
  | succ a ih =>
    have he := C.equation (chain A v a) (chain A v b) (chain A v n)
    have hab : a+b = n := by omega
    rw [← chain_next,← chain_next,← chain_next,ih (b+1) (by omega),
      C.alternate h a b hab.le,C.alternate h a b hab.le,hab,hh,mul_zero,mul_zero] at he
    rw [pow_succ,Nat.cast_succ]
    linear_combination he

theorem adjacent (h : ∀ j < n, ∀ y, C.val v (chain A v j) y = 0)
    (hh : C.val v (chain A v n) (chain A v n) = 0) (hn : Even n) :
    C.val v (chain A v n) (chain A v (n+1)) = 0 := by
  have he := C.next_multiple h hh (n+1) 0 rfl
  have hz : chain A v 0 = v := by simp [chain]
  rw [hz,C.cycle,pow_succ,hn.neg_one_pow,Nat.cast_succ] at he
  have hn' : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : n + 3 ≠ 0)
  apply (mul_eq_zero.mp (show ((n : ℂ)+3) * C.val v (chain A v n)
    (chain A v (n+1)) = 0 from by linear_combination he)).resolve_left hn'

end Solution

end FiniteHilbert.Terminal.Cubic
