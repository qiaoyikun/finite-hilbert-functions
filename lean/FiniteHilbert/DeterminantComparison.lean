import FiniteHilbert.ExpandedDeterminant
import FiniteHilbert.CyclicRegularOrder

/-! Lift an unordered binary specialization to the full regular pencil order at cyclic sources. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

theorem expanded_relabel (L : Blocks ℂ) (f : ℂ → ℂ) :
    expanded (relabel L f) = (expanded L).map f := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    change List.replicate m (f a) ++ expanded (relabel L f) =
      (List.replicate m a ++ expanded L).map f
    rw [List.map_append,List.map_replicate,ih]

theorem assigned (hu : Roots L u) (hv : Roots M v)
    {f : ℂ → ℂ} {σ : Equiv.Perm (Fin n)} (h : v ∘ σ = f ∘ u) :
    total (relabel L f) = total M := by
  apply expanded_perm.mp
  rw [expanded_relabel]
  apply ((roots_iff.mp hu).map f).trans
  rw [List.map_ofFn,← h]
  exact (σ.ofFn_comp_perm v).trans (roots_iff.mp hv).symm

theorem comparison (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)
    (hx : Represents L x) (ht : Thin L) (hy : Represents M y) (hu : Roots L u) (hv : Roots M v) :
    y ≤ x ↔ D.map v ≤ D.map u := by
  refine ⟨roots_le D hx hy hu hv hn,fun h ↦ ?_⟩
  obtain ⟨σ,hs⟩ := BinaryForms.order_lift ((coefficients_iff D hn).mp h)
  obtain ⟨ι,hi⟩ := positions (by omega) hx.properties.1.1 hu
  obtain ⟨f,hf,he⟩ := hi.allowed (by omega) hs
  exact (ht.regular_iff hx hy).mpr ⟨f,hf,assigned hu hv he⟩

end FiniteHilbert.Segre.Determinants
