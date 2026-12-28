import FiniteHilbert.LocalBlockQueries

/-! One block against two blocks gives the first order witness. -/
open FiniteHilbert.PencilIndex
namespace FiniteHilbert.Segre.LocalTest

variable {n m b j : ℕ} {L M : List ℕ} {mode : Bool}

theorem first_contrast (hn : 3 ≤ n) (hm : 2 ≤ m) (ho : mode = false ∨ m ≤ 3) :
    Contrast n m 1 mode [m] [m-1,1] := by
  refine ⟨⟨?_,by simp,?_⟩,⟨?_,?_,?_⟩,⟨1,?_⟩,?_⟩
  · simpa using (show 0 < m by omega)
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  intro f g hf hg i hi hm' he
  rcases ho with rfl|h
  · simp only [readEntry,Bool.false_eq_true,if_false]
    have hv : 2 ≤ n-(n-i) := by omega
    have hu (j) := Nat.mul_le_mul_left j hv
    have hl : f (n-i) = 0 := hf.vanish (Nat.sub_le ..) (fun j _ ↦ by
      have := hu j
      simp
      omega)
    have hr : g (n-i) = 0 := hg.vanish (Nat.sub_le ..) (fun j _ ↦ by
      have := hu j
      simp
      omega)
    exact hl.trans hr.symm
  omega

end FiniteHilbert.Segre.LocalTest
