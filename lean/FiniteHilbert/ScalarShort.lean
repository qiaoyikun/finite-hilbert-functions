import FiniteHilbert.LongScalarSources

/-! Explicit order isomorphisms for the scalar tails of
degree bound zero or one, including arbitrary last degrees. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar

variable {n e : ℕ} (hd : 2 ≤ n) (he : n < e)

def short (i : Fin n) : Classes (hilbert n e) :=
  if i.val = 0 then origin hd he.le else monoClass hd he.le (i.val-1)

theorem short_surj (hn : n ≤ 3) : Function.Surjective (short hd he) := by
  intro x
  rcases strata hd he x with rfl | rfl | ⟨j,hj,hb,rfl⟩ | ⟨r,u,hr,hu,rfl⟩
  · exact ⟨⟨0,by omega⟩,by simp [short]⟩
  · exact ⟨⟨1,by omega⟩,by simp [short]⟩
  · exact ⟨⟨j+1,by omega⟩,by simp [short]⟩
  have := many_length hu
  omega

theorem short_strict (hn : n ≤ 3) : StrictMono (short hd he) := by
  intro i j hij
  have hj : j.val ≠ 0 := by omega
  rw [short,short,if_neg hj]
  split
  · exact lt_of_le_of_ne (least _ he _) (Ne.symm (mono_ne hd he (by omega)))
  rw [show i.val-1 = 0 by omega]
  exact ((covers_mono hd he (by omega : j.val-1 ≤ n-2) (by omega)).mpr rfl).1

def shortChain (hn : n ≤ 3) : Fin n ≃o Classes (hilbert n e) :=
  (short_strict hd he hn).orderIsoOfSurjective _ (short_surj hd he hn)

end FiniteHilbert.LongScalar
