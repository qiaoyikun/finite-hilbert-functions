import FiniteHilbert.ConjugateProjection
import FiniteHilbert.DualClasses

/-!
# The annihilator correspondence commutes with every field automorphism
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.SymSq

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {n q r : ℕ} (σ : ℂ ≃+* ℂ)

theorem twist_perp (A : Projection n q) (w : Space n) :
    twist σ _ w ∈ perp (LinearMap.ker (twistProjection σ A)) ↔
      w ∈ perp (LinearMap.ker A) := by
  rw [mem_perp,mem_perp]
  constructor
  · intro h z hz
    have he := h _ ((twist_ker σ A z).mpr hz)
    rwa [twist_polar,map_eq_zero_iff _ σ.injective] at he
  intro h u hu
  obtain ⟨z,rfl⟩ := (twist σ _).surjective u
  rw [twist_polar,h _ ((twist_ker σ A z).mp hu),map_zero]

theorem DualPair.conjugate {a : Classes [1,n,q]} {b : Classes [1,n,r]}
    (h : DualPair a b) :
    DualPair (twistOrder σ _ a) (twistOrder σ _ b) := by
  obtain ⟨A,B,ha,hb,he⟩ := h
  refine ⟨twistProjection σ A,twistProjection σ B,twistProjection_mem σ ha,
    twistProjection_mem σ hb,?_⟩
  ext w
  obtain ⟨z,rfl⟩ := (twist σ _).surjective w
  rw [twist_ker,twist_perp,he]

theorem dual_twist (hn : 0 < n) (hr : 0 < r) (hs : q+r = monomialCount n 2)
    (a : Classes [1,n,q]) :
    dualClass hn hr hs (twistOrder σ _ a) = twistOrder σ _ (dualClass hn hr hs a) :=
  (dual_eq_iff hn hr hs).mpr ((dual_spec hn hr hs a).conjugate σ)

end FiniteHilbert.SymSq
