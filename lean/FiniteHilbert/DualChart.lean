import FiniteHilbert.DualClasses
import FiniteHilbert.Compressed
import FiniteHilbert.SurjectiveOpen

/-!
# A polynomial chart for complementary quadratic relations

Each row of the dual output map is a relation of the original product.
Move those relations by the polynomial projection to the moving kernel.
The resulting map gives the annihilator on the open where the two
projections remain surjective.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n q r d : ℕ}

theorem poly_laws (F : Law d → Projection n q)
    (hf : ∀ w i, PolyOn lawCoordinates (fun z ↦ F z w i)) (j : LawIndex (n+q)) :
    PolyOn lawCoordinates (fun z ↦ lawCoordinates (law (F z)) j) := by
  obtain ⟨p,hp⟩ := Quad.law_poly n q j
  exact (PolyOn.eval (y := fun z ↦ entries (F z)) (fun i ↦ hf _ _) p).congr
    fun z ↦ (hp _).symm

theorem dual_chart {A : Projection n q} {B : Projection n r}
    (ha : Function.Surjective A) (hb : Function.Surjective B)
    (hk : LinearMap.ker B = perp (LinearMap.ker A)) :
    ∃ F : Law (n+q) → Projection n r,
      (∀ w i, PolyOn lawCoordinates (fun z ↦ F z w i)) ∧ F (law A) = B ∧
      ∀ z, Function.Surjective (compressed n q z) → Function.Surjective (F z) →
        LinearMap.ker (F z) = perp (LinearMap.ker (compressed n q z)) := by
  let v := fun i : Fin r ↦ (polar n).symm ((LinearMap.proj i).comp B)
  have hv (i : Fin r) (w) : polar n (v i) w = B w i := by
    unfold v
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hvk (i : Fin r) : v i ∈ LinearMap.ker A := by
    rw [← perp_perp (LinearMap.ker A),← hk,mem_perp]
    intro w hw
    rw [hv,LinearMap.mem_ker.mp hw]
    rfl
  obtain ⟨Q,hQ,h0,hker⟩ := move_surjective_kernel (compressed n q)
    (compressed_poly n q) (law A) (by rw [compressed_law];exact ha)
  rw [compressed_law] at h0
  let F := fun z ↦ LinearMap.pi (fun i ↦ polar n (Q z (v i)))
  refine ⟨F,?_,?_,?_⟩
  · intro w i
    exact hQ (v i) ((LinearMap.applyₗ w).comp (polar n).toLinearMap)
  · refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    change polar n (Q (law A) (v i)) w = _
    rw [h0 _ (hvk i),hv]
  intro z hs ht
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro w hw
    apply LinearMap.mem_ker.mpr
    funext i
    change polar n (Q z (v i)) w = 0
    rw [polar_symm]
    apply (mem_perp _ _).mp hw
    rcases hker z with hz|⟨_,hz⟩
    · rw [hz];exact Submodule.zero_mem _
    exact hz _
  have hx := dim_perp (LinearMap.ker A)
  rw [← hk] at hx
  have := dim_perp (LinearMap.ker (compressed n q z))
  have := ker_dim ha
  have := ker_dim hb
  have := ker_dim hs
  have := ker_dim ht
  omega

end FiniteHilbert.SymSq
