import FiniteHilbert.ExactCrossProducts
import FiniteHilbert.CrossCoordinateEquivalence

/-! Split the pair by an exact input equivalence without changing either output. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

def chainValue (t : Vec k) (d : ℂ) (p q : ChainSpace k) : Vec 2 :=
  cross t d p.2 q.1.1 q.1.2 + cross t d q.2 p.1.1 p.1.2

def SplitsOff (B : Projection n 2) (t : Vec k) (d : ℂ) (H : Projection r 2) : Prop :=
  ∃ e : Vec n ≃ₗ[ℂ] ChainSpace k × Vec r, ∀ x y,
    tensor B x y = chainValue t d (e x).1 (e y).1 + tensor H (e x).2 (e y).2

theorem Frame.split_off (h : Frame B t d ξ z β) (hf : FreeRows B t)
    (hp : Complement (rowMap ξ z) β P ι π) :
    SplitsOff B t d (pull B ι LinearMap.id) := by
  obtain ⟨w,α,γ,hc,hw,hg⟩ := h.exact_cross hf hp
  obtain ⟨e,he⟩ := h.coordinate_equiv hp hc hw hg
  refine ⟨e,fun x y ↦ ?_⟩
  rw [he,he]
  have hs := hc x y
  rw [tensor_sub_pull] at hs
  exact sub_eq_iff_eq_add.mp hs

theorem SplitsOff.dim (h : SplitsOff B t d H) : n = r + 2*k + 1 := by
  obtain ⟨e,_⟩ := h
  have hd := e.finrank_eq
  rw [finrank_prod,chain_dim] at hd
  simp only [Vec,finrank_pi,Fintype.card_fin] at hd
  omega

end FiniteHilbert.Segre.Compression
