import FiniteHilbert.Quadrics
import FiniteHilbert.QuadraticLocus
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The canonical pairing on the symmetric square

With dual coordinates on the second factor, evaluation at a square
determines the whole pairing. In particular no choice of a scalar
product on the space of quadratic monomials enters the construction.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n : ℕ}

def polarRow (z : Space n) : Dual ℂ (Space n) :=
  lift (QuadraticMap.associatedHom ℂ (quad n z)) (QuadraticMap.associated_isSymm ℂ _)

theorem polarRow_square (z : Space n) (x : Vec n) :
    polarRow z (mul n x x) = quad n z x :=
  (lift_mul _ _ _ _).trans (QuadraticMap.associated_eq_self_apply ℂ _ _)

def pairingMap (n : ℕ) : Space n →ₗ[ℂ] Dual ℂ (Space n) where
  toFun := polarRow
  map_add' z w := by
    apply squares_ext
    intro x
    simp [polarRow_square]
  map_smul' c z := by
    apply squares_ext
    intro x
    simp [polarRow_square]

theorem pairingMap_injective (n : ℕ) : Function.Injective (pairingMap n) := by
  intro z w h
  apply quad_injective
  apply QuadraticMap.ext
  intro x
  rw [← polarRow_square,← polarRow_square]
  exact DFunLike.congr_fun h _

def polar (n : ℕ) : Space n ≃ₗ[ℂ] Dual ℂ (Space n) :=
  LinearEquiv.ofBijective (pairingMap n) ⟨pairingMap_injective n,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (basis n).toDualEquiv.finrank_eq).mp (pairingMap_injective n)⟩

theorem polar_square (z : Space n) (x : Vec n) :
    polar n z (mul n x x) = quad n z x := polarRow_square _ _

theorem polar_symm (z w : Space n) : polar n z w = polar n w z := by
  have he : (polar n).toLinearMap = (polar n).toLinearMap.flip := by
    apply squares_ext
    intro x
    apply squares_ext
    intro y
    simp only [LinearMap.flip_apply,LinearEquiv.coe_coe,polar_square,quad_mul]
    rw [dual_symm x y]
  exact DFunLike.congr_fun (DFunLike.congr_fun he z) w

theorem polar_act (g : Vec n ≃ₗ[ℂ] Vec n) (z w : Space n) :
    polar n (act g z) w = polar n z (act (transpose g) w) := by
  have he : polar n (act g z) = (polar n z).comp (act (transpose g)).toLinearMap := by
    apply squares_ext
    intro u
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,act_mul,polar_square,quad_act]
  exact DFunLike.congr_fun he w

def perp (K : Submodule ℂ (Space n)) : Submodule ℂ (Space n) :=
  K.dualAnnihilator.comap (polar n).toLinearMap

theorem mem_perp (K : Submodule ℂ (Space n)) (w : Space n) :
    w ∈ perp K ↔ ∀ z ∈ K, polar n w z = 0 :=
  Submodule.mem_dualAnnihilator _

theorem dim_perp (K : Submodule ℂ (Space n)) :
    finrank ℂ K + finrank ℂ (perp K) = monomialCount n 2 := by
  rw [perp,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,dim]

@[simp] theorem perp_perp (K : Submodule ℂ (Space n)) : perp (perp K) = K := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact (mem_perp _ z).mpr fun w hw ↦ (polar_symm z w).trans ((mem_perp _ _).mp hw _ hz)
  · have := dim_perp K
    have := dim_perp (perp K)
    omega

theorem perp_act_iff {K L : Submodule ℂ (Space n)} (g : Vec n ≃ₗ[ℂ] Vec n)
    (he : ∀ z, z ∈ K ↔ act g z ∈ L) (w : Space n) :
    w ∈ perp L ↔ act (transpose g) w ∈ perp K := by
  rw [mem_perp,mem_perp]
  have h (z) : polar n w (act g z) = polar n (act (transpose g) w) z := by
    rw [polar_symm,polar_act,polar_symm]
  constructor
  · exact fun hw z hz ↦ (h z).symm.trans (hw _ ((he z).mp hz))
  intro hw z hz
  obtain ⟨u,rfl⟩ := (act g).surjective z
  exact (h u).trans (hw _ ((he u).mpr hz))

variable {q r : ℕ}

theorem ker_dim {A : Projection n q} (ha : Function.Surjective A) :
    q + finrank ℂ (LinearMap.ker A) = monomialCount n 2 := by
  have h := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ha,finrank_top,dim,show finrank ℂ (Vec q) = q by simp [Vec]] at h
  exact h

theorem quotient_projection (K : Submodule ℂ (Space n))
    (hd : q + finrank ℂ K = monomialCount n 2) :
    ∃ A : Projection n q, Function.Surjective A ∧ LinearMap.ker A = K := by
  have he : finrank ℂ (Space n ⧸ K) = finrank ℂ (Vec q) := by
    have ht := K.finrank_quotient_add_finrank
    rw [dim,← hd] at ht
    simpa [Vec] using Nat.add_right_cancel ht
  let g := LinearEquiv.ofFinrankEq _ _ he
  refine ⟨g.toLinearMap.comp K.mkQ,g.surjective.comp K.mkQ_surjective,?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr g.injective),K.ker_mkQ]

theorem perp_projection {A : Projection n q} (ha : Function.Surjective A)
    (hs : q + r = monomialCount n 2) :
    ∃ B : Projection n r, Function.Surjective B ∧ LinearMap.ker B = perp (LinearMap.ker A) := by
  apply quotient_projection
  have := dim_perp (LinearMap.ker A)
  have := ker_dim ha
  omega

end FiniteHilbert.SymSq
