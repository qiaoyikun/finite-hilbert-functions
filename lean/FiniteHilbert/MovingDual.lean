import FiniteHilbert.Projection
import FiniteHilbert.Rectangular
import FiniteHilbert.SymmetricSquare
import FiniteHilbert.PolynomialTests

/-!
# Lifting functionals vanishing on a radical power

On a constant-rank locus the annihilator of a radical power has constant
dimension. The polynomial kernel construction applies to the dual equations
obtained by continuing a spanning family of words.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

variable {m n : ℕ} {β γ : Law m}

def PolyDual (f : Law m → Dual ℂ (Vec m)) :=
  ∀ v : Law m → Vec m, PolyVector v → PolyOn lawCoordinates (fun z ↦ f z (v z))

theorem PolyDual.const (f : Dual ℂ (Vec m)) : PolyDual (fun _ ↦ f) :=
  fun _ h ↦ poly_dual h f

theorem lift_dual (β γ : Law m) (n : ℕ)
    (hd : finrank ℂ (powerFromOne β n) = finrank ℂ (powerFromOne γ n))
    (l : Dual ℂ (Vec m)) (hl : ∀ x ∈ powerFromOne γ n, l x = 0) :
    ∃ f : Law m → Dual ℂ (Vec m), PolyDual f ∧ f γ = l ∧
      ∀ z ∈ lawOrbit β, ∀ x ∈ powerFromOne z n, f z x = 0 := by
  let P := powerFromOne γ n
  let B := Pi.basisFun ℂ (Fin m)
  let D := SymSq.dual m
  let U := fun z ↦ (powerFromOne z n).dualAnnihilator.map D.symm.toLinearMap
  have hU (z a) : a ∈ U z ↔ ∀ v ∈ powerFromOne z n, D a v = 0 := by
    rw [← Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
      exact hb
    exact fun h ↦ ⟨D a,h,D.symm_apply_apply _⟩
  obtain ⟨r,hr⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  choose V hV he hm using
    fun i ↦ Projects.extend_vector (γ := γ) (n := n) (r (B i)).property
  let S := fun z ↦ LinearMap.pi (fun i ↦ D (V i z))
  have hS (z a i) : S z a i = D a (V i z) := SymSq.dual_symm _ _
  have hp : PolynomialOperator S := by
    intro a i
    simp only [hS]
    exact poly_dual (hV i) _
  have hle (z) : U z ≤ LinearMap.ker (S z) := by
    intro a ha
    exact LinearMap.mem_ker.mpr (funext fun i ↦ (hS z a i).trans ((hU _ _).mp ha _ (hm i z)))
  have hk : LinearMap.ker (S γ) = U γ := by
    refine le_antisymm ?_ (hle γ)
    intro a ha
    have hz : (D a).comp (P.subtype.comp r) = 0 := by
      apply B.ext
      intro i
      have hh := congrFun (LinearMap.mem_ker.mp ha) i
      rw [hS,he] at hh
      exact hh
    apply (hU _ _).mpr
    intro v hv
    have hr' : r v = ⟨v,hv⟩ := DFunLike.congr_fun hr (⟨v,hv⟩ : P)
    simpa only [LinearMap.comp_apply,LinearMap.zero_apply,hr',Submodule.subtype_apply]
      using DFunLike.congr_fun hz v
  obtain ⟨Q,hQ,hid,hlift⟩ := MovingKernel.lift S hp γ
  let a := D.symm l
  refine ⟨fun z ↦ D (Q z a),?_,by simp only [hid,a,D.apply_symm_apply],?_⟩
  · intro v hv
    have hsum (z) : ∑ i, v z i • B i = v z := B.sum_repr (v z)
    refine (PolyOn.sum (f := fun z i ↦ v z i * D (B i) (Q z a))
      (fun i ↦ (hv i).mul (poly_dual (hQ a) _))).congr ?_
    intro z
    conv_rhs => rw [← hsum z,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul,smul_eq_mul,show D (B i) (Q z a) = D (Q z a) (B i) from SymSq.dual_symm _ _]
  rintro z ⟨g,hg⟩
  apply (hU _ _).mp
  apply hlift z _ (hle z)
  · rw [hk]
    unfold U
    rw [D.symm.finrank_map_eq,D.symm.finrank_map_eq]
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (powerFromOne z n)
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq P
    have h3 : finrank ℂ (powerFromOne z n) = finrank ℂ P := by
      rw [map_powers hg,g.finrank_map_eq]
      exact hd
    rw [h3] at h1
    exact Nat.add_left_cancel (h1.trans h2.symm)
  rw [hk]
  exact ⟨l,(Submodule.mem_dualAnnihilator _).mpr hl,rfl⟩

end FiniteHilbert
