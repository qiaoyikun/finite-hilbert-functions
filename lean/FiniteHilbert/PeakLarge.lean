import FiniteHilbert.PeakReduction
import FiniteHilbert.PeakCompare

/-! The complete list of maximizers from length seven on. -/

open HilbertModality
namespace FiniteHilbert.Length.Maxima
open Family

variable {l : ℕ} {H : HF} (k : Kind)

def Kind.leaders (k : Kind) (l : ℕ) : List Pattern :=
  (k.pick l).form l :: if Tie k l then [grid.form l] else []

theorem upper (hl : 7 ≤ l) (h : H ∈ functions l) :
    k.get (size H) ≤ k.best l ∧
      (k.get (size H) = k.best l → H ∈ (k.leaders l).map Pattern.expand) := by
  obtain ⟨hf,hs⟩ := mem_functions.mp h
  obtain ⟨r⟩ := Row.complete.mpr ((finite_list _).mp hf)
  rcases reduce_row r hs with ⟨c,hc,rfl⟩|⟨c,hc,hv,he⟩
  · rw [(realized hl c hc).2]
    have hm := comparison k c hc
    refine ⟨hm.1,fun he ↦ ?_⟩
    rcases hm.2.mp he with rfl|⟨ht,rfl⟩
    · simp [Kind.leaders]
    rw [Kind.leaders,if_pos ht]
    simp
  have ha : k.get (size H) < k.atLength l c := by
    cases k
    · exact hv
    exact he
  have hb := ha.trans_le (comparison k c hc).1
  exact ⟨hb.le,fun e ↦ (hb.ne e).elim⟩

theorem large_correct (hl : 7 ≤ l) :
    H ∈ (k.leaders l).map Pattern.expand ↔ H ∈ functions l ∧ k.get (size H) = k.best l := by
  constructor
  · have hv (c : Family) (hc : c.Allowed l) (hw : c = k.pick l ∨ Tie k l ∧ c = grid) :
        (c.form l).expand ∈ functions l ∧ k.get (size (c.form l).expand) = k.best l := by
      obtain ⟨h,h'⟩ := realized hl c hc
      exact ⟨h,by rw [h']; exact (comparison k c hc).2.mpr hw⟩
    rw [Kind.leaders,List.map_cons,List.mem_cons]
    rintro (rfl|h)
    · exact hv _ (pick_allowed k l) (.inl rfl)
    split at h
    · rename_i ht
      rw [List.map_singleton,List.mem_singleton] at h
      exact h.symm ▸ hv grid trivial (.inr ⟨ht,rfl⟩)
    simp at h
  exact fun ⟨h,e⟩ ↦ (upper k hl h).2 e

theorem tie_distinct : (twos.form 88).expand ≠ (grid.form 88).expand := by
  intro h
  have e := congrArg embDim h
  change 3 = 2 at e
  contradiction

theorem large_nodup (l : ℕ) : ((k.leaders l).map Pattern.expand).Nodup := by
  rw [Kind.leaders]
  split
  · rename_i ht
    rw [Kind.pick,if_pos (twos_of_tie k ht)]
    rcases ht with ⟨rfl,rfl⟩
    simp [tie_distinct]
  simp

end FiniteHilbert.Length.Maxima
