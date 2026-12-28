import FiniteHilbert.BinaryFactors
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Recovering an unordered tuple from the monic relation
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L : HF} {d : ℕ}

/-- The elementary symmetric functions read in descending degree. -/
def readRoots (L : HF) (i : Fin (deg L)) : Module.Dual ℂ (Form L) :=
  coefficient L (deg L - (i.val + 1))

theorem read_affine (u : Vec (deg L)) (i : Fin (deg L)) :
    readRoots L i (affine L u) = elementary u i := by
  change (dehom L (affine L u)).coeff (deg L - (i.val + 1)) = _
  rw [affine_polynomial,Finset.prod_X_add_C_coeff _ _ (by simp)]
  have h : deg L - (deg L - (i.val + 1)) = i.val + 1 := by omega
  simp [elementary,MvPolynomial.esymm,map_sum,map_prod,h]

theorem perm_of_elementary {u v : Vec d} (he : elementary u = elementary v) :
    ∃ σ : Equiv.Perm (Fin d), u = v ∘ σ := by
  have hh : Limit (elementary '' {u}) (elementary v) := by
    rw [← he]
    exact fun _ h ↦ h _ ⟨u,rfl,rfl⟩
  obtain ⟨σ,hσ⟩ := order_lift hh
  refine ⟨σ,?_⟩
  ext i
  exact (sub_eq_zero.mp (hσ.test ((PolyOn.coord id i).sub (.const _ (u i)))
    (by rintro y rfl; exact sub_self _))).symm

theorem affine_eq {u v : Vec (deg L)} :
    affine L u = affine L v ↔ ∃ σ : Equiv.Perm (Fin (deg L)), u = v ∘ σ := by
  constructor
  · intro e
    apply perm_of_elementary
    ext i
    rw [← read_affine (L := L),← read_affine (L := L),e]
  rintro ⟨σ,rfl⟩
  exact affine_perm v σ

end FiniteHilbert.BinaryForms
