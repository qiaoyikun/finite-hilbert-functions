import FiniteHilbert.AdjoinSplitting
import FiniteHilbert.AdjoinImage
import FiniteHilbert.QuadraticDerivations

/-! Adding unused generators shifts the presentation dimension by the active rank. -/
noncomputable section
open HilbertModality Module FiniteHilbert.OrbitParam
namespace FiniteHilbert.SymSq

variable {m n q : ℕ} {A : Projection n q} {f : Vec m →ₗ[ℂ] Vec n}
    {g : Vec n →ₗ[ℂ] Vec m}

open Presentation

theorem presentation_quotient {a : Classes [1,n,q]} (ha : law A ∈ orbit a) :
    fiberDimension a = finrank ℂ (Endom n ⧸ stabilizer (LinearMap.ker A)) := by
  apply Nat.add_right_cancel (m := finrank ℂ (stabilizer (LinearMap.ker A)))
  rw [presentation_dim (surj_of_orbit ha) ha,Submodule.finrank_quotient_add_finrank]
  simp [Endom,finrank_linearMap,Vec,pow_two]

theorem split_ker_dim (h : ∀ x, f (g x) = x) :
    finrank ℂ (LinearMap.ker f) = m - n := by
  have hs : Function.Surjective f := fun x ↦ ⟨_,h x⟩
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  simp only [Vec,finrank_pi,Fintype.card_fin] at he
  change n + finrank ℂ (LinearMap.ker f) = m at he
  omega

theorem product_linear_rank {V X Y : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] :
    finrank ℂ (V × (X →ₗ[ℂ] Y)) = finrank ℂ V + finrank ℂ X * finrank ℂ Y := by
  rw [finrank_prod,finrank_linearMap]

set_option maxHeartbeats 660000 in
theorem presentation_pull {a : Classes [1,n,q]} {b : Classes [1,m,q]} (ha : law A ∈ orbit a)
    (h : ∀ x, f (g x) = x) (hb : law (pull A f LinearMap.id) ∈ orbit b) :
    fiberDimension b = fiberDimension a + (m - n) * activeDim a := by
  rw [presentation_quotient hb,presentation_quotient ha,
    (variationsEquiv (surj_of_orbit ha) h).finrank_eq,product_linear_rank (X := LinearMap.ker f) (Y := LinearMap.range (tensor A)),
    split_ker_dim h,active_rank ha]

theorem adjoin_dimension (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) (a : Classes [1,n,q]) :
    fiberDimension (adjoin hn hq hm a) = fiberDimension a + (m - n) * activeDim a := by
  obtain ⟨P,hP⟩ := projection_in_orbit a
  obtain ⟨f,u,h⟩ := split_over (show finrank ℂ (Vec n) ≤ finrank ℂ (Vec m)
    by simpa [Vec] using hm)
  let z : Locus [1,m,q] := ⟨law (pull P f LinearMap.id),
    mem (hn.trans_le hm) hq (split_surj (surj_of_orbit hP) h)⟩
  have hb : law (pull P f LinearMap.id) ∈ orbit (ofLaw z) := law_in_orbit z
  have hk : Adds a (ofLaw z) := ⟨P,_,hP,hb,split_mutual P h⟩
  rw [Adds.eq hn hq hm hk]
  exact presentation_pull hP h hb

end FiniteHilbert.SymSq
