import FiniteHilbert.CyclicCommonArrows
import FiniteHilbert.CommonCounts

/-! Count the simultaneous upper covers of any nonempty collection of two-root cyclic pencils. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)
open BinaryForms.Common
variable {J : Finset ℕ}

theorem shared_count (hn : 2 ≤ n) (hv : Labels n J) (hne : J.Nonempty) :
    (shared n J).encard =
      if demand J ≤ n ∧ 3 ≤ capacity n J then
        if capacity n J = 3 then 1 else ⊤
      else 0 := by
  let A := BinaryForms.relationDiagram hn
  rw [shared_eq A hn hv hne,(lift_injective A hn).injOn.encard_image,size_full _ hv]

theorem shared_large (hn : 2 ≤ n) (hv : Labels n J) (hne : J.Nonempty)
    (hw : demand J ≤ n) (hs : 4 ≤ capacity n J) : Nonempty (↥(shared n J) ≃ ℂ) := by
  let A := BinaryForms.relationDiagram hn
  rw [shared_eq A hn hv hne]
  obtain ⟨e⟩ := large_full A hv hw hs
  exact ⟨(Equiv.Set.image _ _ (lift_injective A hn)).symm.trans e⟩

theorem sharp_support (hv : Labels n J) (hne : J.Nonempty)
    (hw : demand J ≤ n) (hs : 3 ≤ capacity n J) :
    (∀ u, liftClass D hn (D.map u) ∈ shared n J → BinaryForms.distinct u ≤ capacity n J) ∧
    ∃ u, liftClass D hn (D.map u) ∈ shared n J ∧ BinaryForms.distinct u = capacity n J := by
  rw [shared_eq D hn hv hne]
  have heq (u : Vec n) :
      liftClass D hn (D.map u) ∈ liftClass D hn '' BinaryForms.Common.sources D J ↔
        D.map u ∈ BinaryForms.Common.sources D J := by
    simp [Set.mem_image,(lift_injective D hn).eq_iff]
  simp only [heq]
  refine ⟨fun u h ↦ (BinaryForms.Common.support_le ((map_mem D).mp h).2).2,?_⟩
  obtain ⟨u,he,h⟩ := max_support D hv hw hs
  exact ⟨u,h,he⟩

end FiniteHilbert.Segre.Determinants
