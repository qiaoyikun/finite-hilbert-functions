import FiniteHilbert.RestrictedProducts

/-!
# Polynomial identities under specialization

To test a product identity involving an element of the annihilator of a
power, move this element by a polynomial map which is the identity at
the special point. No equivariant choice of a basis is required.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

variable {m : ℕ} {β γ : Law m} {u v : Law m → Vec m}

def PolyVector (u : Law m → Vec m) :=
  ∀ i, PolyOn lawCoordinates (fun z ↦ u z i)

theorem PolyVector.const (x : Vec m) : PolyVector (fun _ ↦ x) :=
  fun _ ↦ PolyOn.const _ _

theorem PolyVector.mul (hu : PolyVector u) (hv : PolyVector v) :
    PolyVector (fun z ↦ z (u z) (v z)) :=
  PolyOn.law_apply (β := id) (u := u) (v := v) (PolyOn.coord _) hu hv

theorem Degenerates.zero (h : Degenerates β γ) {p : Law m → ℂ}
    (hp : PolyOn lawCoordinates p) (hb : ∀ z ∈ lawOrbit β, p z = 0) : p γ = 0 := by
  obtain ⟨f,hf⟩ := hp
  exact (hf γ).trans (mem_lawClosure.mp h f (mem_equations.mpr
    fun z hz ↦ (hf z).symm.trans (hb z hz)))

theorem Degenerates.vanish (h : Degenerates β γ) (hu : PolyVector u)
    (hb : ∀ z ∈ lawOrbit β, u z = 0) : u γ = 0 := by
  funext i
  exact h.zero (hu i) (fun z hz ↦ by rw [hb z hz]; rfl)

theorem lift_vector (β γ : Law m) (U : Submodule ℂ (Vec m)) (x : Vec m) (n : ℕ)
    (hb : ∀ v ∈ powerFromOne β n, U ≤ LinearMap.ker (β v))
    (hc : LinearMap.ker (γ (PowerTest x n γ)) = U)
    {y : Vec m} (hy : y ∈ U) :
    ∃ f : Law m → Vec m, PolyVector f ∧ f γ = y ∧
      ∀ z (g : Vec m ≃ₗ[ℂ] Vec m), (∀ a b, g (β a b) = z (g a) (g b)) →
        ∃ v ∈ U, g v = f z := by
  let S := fun z : Law m ↦ z (PowerTest x n z)
  have hs : PolynomialOperator S := fun v ↦
    (PolyVector.mul (u := PowerTest x n) (poly_powerTest x n) (PolyVector.const v))
  obtain ⟨Q,hQ,hid,hl⟩ := MovingKernel.lift S hs γ
  change LinearMap.ker (S γ) = U at hc
  rw [hc] at hl
  refine ⟨fun z ↦ Q z y,hQ y,hid y,?_⟩
  intro z g hg
  have hu : U.map g.toLinearMap ≤ LinearMap.ker (S z) := by
    intro w hw
    obtain ⟨v,hv,hv'⟩ : PowerTest x n z ∈ (powerFromOne β n).map g.toLinearMap :=
      map_powers hg n ▸ powerTest_mem x n z
    obtain ⟨a,ha,rfl⟩ := hw
    have hh : β v a = 0 := hb v hv ha
    have hv'' : g v = PowerTest x n z := hv'
    change z (PowerTest x n z) (g a) = 0
    rw [← hv'', ← hg, hh, map_zero]
  exact hl z _ hu (g.finrank_map_eq U) _ hy

end FiniteHilbert
