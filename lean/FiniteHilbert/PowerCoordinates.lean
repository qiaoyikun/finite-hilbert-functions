import FiniteHilbert.RootPairing

/-! Hankel matrix entries in coordinates independent of the polynomial. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

variable {K : Type*} [Field K] {p d g : K[X]}
variable {n : ℕ}

def powerMap (hp : p.Monic) (hd : p.natDegree = n) :
    (Fin n → K) ≃ₗ[K] AdjoinRoot p :=
  (Pi.basisFun K (Fin n)).equiv (AdjoinRoot.powerBasis' hp).basis
    (Fin.castOrderIso hd.symm).toEquiv

theorem powerMap_apply (hp : p.Monic) (hd : p.natDegree = n) (i : Fin n) :
    powerMap hp hd (Pi.basisFun K (Fin n) i) = AdjoinRoot.mk p (Polynomial.X^i.val) := by
  rw [powerMap,Basis.equiv_apply,PowerBasis.basis_eq_pow,map_pow]
  rfl

def entry {R : Type*} [CommRing R] (p : R[X]) (n e : ℕ) (i j : Fin n) : R :=
  ((Polynomial.X^(i.val+j.val+e)) %ₘ p).coeff (n-1)

theorem power_entry (hp : p.Monic) (hd : p.natDegree = n) (e : ℕ) (i j : Fin n) :
    productForm hp ((companionOp p ^ e) (powerMap hp hd (Pi.basisFun K (Fin n) i)))
      (powerMap hp hd (Pi.basisFun K (Fin n) j)) = entry p n e i j := by
  rw [powerMap_apply,powerMap_apply,companionOp,times_pow,times_mk]
  change residue hp (AdjoinRoot.mk p _ * AdjoinRoot.mk p _) = _
  rw [← map_mul,residue_mk,← pow_add,← pow_add,hd,entry]
  rw [show e+i.val+j.val = i.val+j.val+e by omega]

end FiniteHilbert.Segre.Collision
