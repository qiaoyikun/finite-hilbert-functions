import FiniteHilbert.PencilCross
import FiniteHilbert.SimultaneousCongruence

/-! A regular symmetric pencil is classified by one operator up to projective similarity. -/
noncomputable section
open Module FiniteHilbert.Congruence
namespace FiniteHilbert.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

variable [FiniteDimensional K U]

theorem Fraction.transports {u : U ≃ₗ[K] V} (h : Regular B first) (k : Regular C first)
    (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x) (hw : Coeff w a b c d)
    (f : Fraction (op h) (op k) u a b c d) :
    Transports w u (partner (f.regular h hw) k u) B C := by
  let h' := f.regular h hw
  have h₀ (x y) : first (w (B x y)) = first (C (u x) (partner h' k u y)) := by
    rw [hs',partner_pair,hs y x]
  intro x y
  apply split_rows (h₀ x y)
  rw [← ratio_spec k second]
  change _ = first (C (op k (u x)) _)
  rw [← f.intertwine h k hw,← h₀]
  exact (ratio_spec h' (w.dualMap second) x y).symm

theorem classification [IsAlgClosed K] [NeZero (2 : K)] [FiniteDimensional K V]
    (h : Regular B first) (k : Regular C first)
    (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x) :
    (∃ (w : Rows K ≃ₗ[K] Rows K) (g : U ≃ₗ[K] V), Transports w g g B C) ↔
    ProjectiveSimilarity (op h) (op k) := by
  constructor
  · rintro ⟨w,g,ht⟩
    obtain ⟨a,b,c,d,hd,hw⟩ := coefficients w
    exact ⟨g,a,b,c,d,fraction_of_transport h k ht hw hd⟩
  rintro ⟨u,a,b,c,d,f⟩
  obtain ⟨w,hw⟩ := from_coeff f.det
  have ht := f.transports h k hs hs' hw
  obtain ⟨g,hg⟩ := symmetrize C hs' u (partner (f.regular h hw) k u)
    (fun x y ↦ by rw [← ht,← ht,hs])
  exact ⟨w,g,fun x y ↦ (ht x y).trans (hg x y)⟩

end FiniteHilbert.RegularPencil
