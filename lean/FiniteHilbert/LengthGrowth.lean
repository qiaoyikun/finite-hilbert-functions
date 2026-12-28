import FiniteHilbert.LengthSums
import FiniteHilbert.LengthBounds

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


open Filter Asymptotics Topology

/-- The two explicit main terms retain the floor in the paper. -/
def vertexMain (l : ℕ) : ℝ :=
  let m : ℝ := cutoff l
  m*(m+1)*(m+5)/6 + ((l-1).choose 2 : ℝ)

def coverMain (l : ℕ) : ℝ :=
  let m : ℝ := cutoff l
  m*(m+1)*(m+2)/3 + ((l-2).choose 2 : ℝ)

def vertexError (l : ℕ) : ℝ := vertices l - vertexMain l
def coverError (l : ℕ) : ℝ := covers l - coverMain l

theorem exact_errors {l : ℕ} (hl : 3 ≤ l) :
    vertexError l = (remainder l).1 - (3:ℝ) ∧
    coverError l = ((remainder l).2 : ℝ) - cutoff l - 1 := by
  have h := exact_totals l
  rw [totals_eq,Prod.mk.injEq] at h
  simp only [Prod.fst_add,Prod.snd_add] at h
  obtain ⟨hv,he⟩ := chain_sums hl
  obtain ⟨ht,hs⟩ := triangle_sums hl
  have hv' : ((chainSum l).1 : ℝ) + 1 = ((l-1).choose 2 : ℝ) := by exact_mod_cast hv
  have ht' : 6*(((triangleSum ((l-3)/4)).1 : ℝ)+2) =
      (cutoff l : ℝ)*(cutoff l+1)*(cutoff l+5) := by exact_mod_cast ht
  have hs' : 3*(((triangleSum ((l-3)/4)).2 : ℝ)+cutoff l+1) =
      (cutoff l : ℝ)*(cutoff l+1)*(cutoff l+2) := by exact_mod_cast hs
  simp only [vertexError,coverError,vertexMain,coverMain,h.1,h.2,he,Nat.cast_add,
    ← hv',← ht',← hs']
  constructor <;> ring

theorem num_estimate :
    (fun l ↦ (num l : ℝ) - 5/4 * l) =O[atTop] (fun l ↦ Real.log l) := by
  rw [num_f]
  exact f_log

theorem num_limit : Tendsto (fun l ↦ (num l : ℝ) / l) atTop (𝓝 (5/4)) :=
  slope _ _ num_estimate

theorem vertex_estimate : vertexError =O[atTop] (fun l ↦ (l : ℝ)) := by
  apply IsBigO.of_bound 20
  filter_upwards [eventually_ge_atTop 31] with l hl
  have hb : ((remainder l).1 : ℝ) ≤ 20*l := by exact_mod_cast (remainder_bound hl).1
  have hl' : 31 ≤ (l : ℝ) := by exact_mod_cast hl
  rw [(exact_errors (by omega : 3 ≤ l)).1,Real.norm_eq_abs,
    Real.norm_of_nonneg (Nat.cast_nonneg _),abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (remainder l).1]

theorem cover_estimate : coverError =O[atTop] (fun l ↦ (l : ℝ)) := by
  apply IsBigO.of_bound 20
  filter_upwards [eventually_ge_atTop 31] with l hl
  have hb : ((remainder l).2 : ℝ) ≤ 20*l := by exact_mod_cast (remainder_bound hl).2
  have hl' : 31 ≤ (l : ℝ) := by exact_mod_cast hl
  have hm : (cutoff l : ℝ) ≤ l := by exact_mod_cast (show cutoff l ≤ l by unfold cutoff;omega)
  rw [(exact_errors (by omega : 3 ≤ l)).2,Real.norm_eq_abs,
    Real.norm_of_nonneg (Nat.cast_nonneg _),abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (remainder l).2,
    Nat.cast_nonneg (α := ℝ) (cutoff l)]

end FiniteHilbert.Length
