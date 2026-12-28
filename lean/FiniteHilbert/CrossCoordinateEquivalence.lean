import FiniteHilbert.CrossCoordinateKernel

/-! Identify the original vector space with the product of block and residual coordinates. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}
variable {α : Vec n →ₗ[ℂ] Vec k} {γ : Dual ℂ (Vec n)}

abbrev ChainSpace (k : ℕ) := (Vec k × ℂ) × Vec k

theorem chain_dim (k : ℕ) : finrank ℂ (ChainSpace k) = 2*k + 1 := by
  simp only [ChainSpace,finrank_prod,Vec,finrank_pi,Fintype.card_fin,finrank_self]
  omega

theorem Frame.coordinate_equiv (h : Frame B t d ξ z β)
    (hp : Complement (rowMap ξ z) β P ι π)
    (hc : CrossBlock (B - pull H w LinearMap.id) t d α β γ)
    (hw : ∀ x, β x = 0 → w x = π x)
    (hg : ∀ x, β x = 0 → π x = 0 → γ x = (P x).2) :
    ∃ e : Vec n ≃ₗ[ℂ] ChainSpace k × Vec r, ∀ x, e x = (((α x,γ x),β x),w x) := by
  let F := ((α.prod γ).prod β).prod w
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change (((α x,γ x),β x),w x) = (((0,0),0),0) at hx
    simp only [Prod.mk.injEq] at hx
    exact h.zero_coordinates hp hc hw hg hx.1.1.1 hx.1.1.2 hx.1.2 hx.2
  have he : finrank ℂ (Vec n) = finrank ℂ (ChainSpace k × Vec r) := by
    rw [finrank_prod,chain_dim]
    simp only [Vec,finrank_pi,Fintype.card_fin]
    have := hp.dim
    omega
  exact ⟨LinearEquiv.ofBijective F ⟨hi,
    (injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩,fun _ ↦ rfl⟩

end FiniteHilbert.Segre.Compression
