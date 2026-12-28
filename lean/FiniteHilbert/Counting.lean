import FiniteHilbert.LengthLimits
import FiniteHilbert.Density

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


open Filter Asymptotics Topology

/-- The denominator here counts all admissible functions, with no
restriction on modality. -/
theorem density :
    Tendsto (fun l ↦ (num l : ℝ) / denominator l) atTop (𝓝 0) := by
  simpa using (sparse_modalities 0).1

/-- Theorem 7.1. All quantities on the left are defined by the actual
class and cover counts for the distinct Hilbert functions of length l. -/
theorem counting_by_length :
    ((fun l ↦ (num l : ℝ) - 5/4 * l) =O[atTop] (fun l ↦ Real.log l)) ∧
    ((fun l ↦ (vertices l : ℝ) - vertexMain l) =O[atTop] (fun l ↦ (l : ℝ))) ∧
    ((fun l ↦ (covers l : ℝ) - coverMain l) =O[atTop] (fun l ↦ (l : ℝ))) ∧
    Tendsto (fun l ↦ (num l : ℝ) / denominator l) atTop (𝓝 0) ∧
    Tendsto (fun l ↦ (vertices l : ℝ) / (l : ℝ)^3) atTop (𝓝 (1/384)) ∧
    Tendsto (fun l ↦ (covers l : ℝ) / (l : ℝ)^3) atTop (𝓝 (1/192)) ∧
    Tendsto (fun l ↦ (vertices l : ℝ) / (num l * (l : ℝ)^2)) atTop (𝓝 (1/480)) :=
  ⟨num_estimate,vertex_estimate,cover_estimate,density,vertex_limit,cover_limit,mean_limit⟩

theorem length_six :
    functions 6 = admissible 6 ∧ num 6 = 8 ∧ vertices 6 = 25 ∧ covers 6 = 20 :=
  ⟨all_small le_rfl,totals_six⟩

end FiniteHilbert.Length
