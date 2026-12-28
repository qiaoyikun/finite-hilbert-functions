import FiniteHilbert.CompanionDirections
import FiniteHilbert.DiagonalChartCount

/-! Use square roots of the four output multipliers to identify actual law orbits. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ}

theorem scaled_orbit (hi : ∀ a b : ℂ, a • A + b • B = 0 → a = 0 ∧ b = 0)
    (hs : ∀ i, s i ≠ 0) (he : ∀ i, directions A B w i = s i • ![1,u i]) :
    law (Diagonal.pencil u) ∈ lawOrbit (Pencil.law w) := by
  choose c hc using fun i ↦ IsAlgClosed.exists_pow_nat_eq (s i) (by decide : 0 < 2)
  have hn (i) : c i ≠ 0 := by
    intro h
    exact hs i (by rw [← hc,h]; norm_num)
  refine ⟨LinearEquiv.ofBijective (change c A B) (change_bijective hn hi),?_⟩
  exact change_product (fun i ↦ by rw [hc]; exact he i)

theorem family_of_directions (hi : ∀ a b : ℂ, a • A + b • B = 0 → a = 0 ∧ b = 0)
    (hs : ∀ i, s i ≠ 0) (he : ∀ i, directions A B w i = s i • ![1,u i])
    (hp : (singles u).Perm (singles (slopes x))) :
    family x ∈ lawOrbit (Pencil.law w) := by
  refine lawOrbit_trans (scaled_orbit hi hs he) ?_
  obtain ⟨f,hf⟩ := ((Diagonal.has u).perm hp).orbit (Diagonal.has (slopes x))
  unfold family
  rw [← hf]
  exact pull_invertible _ f.bijective Function.bijective_id

end FiniteHilbert.Segre.Four.Chart
