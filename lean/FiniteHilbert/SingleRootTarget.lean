import FiniteHilbert.IsolateLabel

/-! The order below any regular source is numerical on the one-root stratum. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem constant_length (L : Blocks ℂ) (t s : ℂ) :
    total (relabel L (fun _ ↦ t)) s = if t = s then size L else 0 := by
  induction L with
  | nil => simp [relabel]
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    change total ((t,m)::relabel L (fun _ ↦ t)) s = _
    rw [total_cons,ih,size_cons]
    split <;> simp

theorem Ranked.single_length (hr : Ranked rows) (ht : rootsOf rows.flatten = {t}) (c : ℕ) :
    total (rows.drop c).flatten t = tails rows c := by
  have hs := support_drop (List.Perm.refl rows.flatten) c
  rw [ht] at hs
  simpa [tails] using (sum_total_iff (hr.drop c).valid_flat {t}).mpr hs

theorem Ranked.single_iff (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y)
    (hc : (rootsOf other.flatten).card = 1) : y ≤ x ↔ tails rows ≤ tails other := by
  refine ⟨hr.tails_mono hs hx hy,?_⟩
  intro h
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hc
  let f : ℂ → ℂ := fun _ ↦ t
  refine (hr.regular_iff (List.Perm.refl _) hx hy).mpr
    ⟨f,.inr ⟨0,t,t,by funext a; simp [f,BinaryForms.exception]⟩,?_⟩
  apply ((hr.merge f).dominates_iff hs).mpr
  intro c a
  rw [mergeRows,← List.map_drop]
  change total (joined (rows.drop c) f) a ≤ _
  rw [joined_total,constant_length]
  by_cases he : t = a
  · subst a
    rw [if_pos rfl,hs.single_length ht]
    exact h c
  simp [he]

end FiniteHilbert.Segre.Collision
