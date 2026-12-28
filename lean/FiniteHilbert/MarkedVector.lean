import FiniteHilbert.LongScalarStandard
import FiniteHilbert.MarkedDegree
import FiniteHilbert.MarkedMobius

/-! One affine comparison for each candidate target mark. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

open FiniteHilbert.Dense

def normalize (d : ℕ) (p : ℂ[X]) : Vec (d+1) :=
  fun i ↦ canonical d p.coeff i

theorem normalize_eq (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    normalize d p = normalize d q ↔ LongScalar.Affine p q := by
  have hd : 2 ≤ d+2 := by omega
  have he : d+2 < d+3 := by omega
  have rp : Reads (RingHom.id ℂ) (d+2-2) p.coeff p := ⟨hp,fun _ _ ↦ rfl⟩
  have rq : Reads (RingHom.id ℂ) (d+2-2) q.coeff q := ⟨hq,fun _ _ ↦ rfl⟩
  have h := (LongScalar.standard_iff hd he rp rq).trans
    (LongScalar.atPolynomial_eq hd he hp hq)
  rw [standard,standard,List.ofFn_inj] at h
  exact h

theorem canonical_affine (hp : p.natDegree ≤ d) :
    LongScalar.Affine (Dense.expand (RingHom.id ℂ) d (canonical d p.coeff)) p := by
  have hd : 2 ≤ d+2 := by omega
  have he : d+2 < d+3 := by omega
  have rp : Reads (RingHom.id ℂ) (d+2-2) p.coeff p := ⟨hp,fun _ _ ↦ rfl⟩
  exact (LongScalar.atPolynomial_eq hd he (reads_expand _ _ _).bound hp).mp
    (LongScalar.canonical_class hd he rp).symm

def vector (u : Vec d) (i : Fin d) : Vec (d+1) :=
  normalize d (polynomial u (u i))

theorem vector_eq {i j : Fin d} : vector u i = vector v j ↔
    LongScalar.Affine (polynomial u (u i)) (polynomial v (v j)) :=
  normalize_eq (bound u _) (bound v _)

theorem vector_match (σ : Equiv.Perm (Fin d)) (h : v ∘ σ ∈ images u) (i : Fin d) :
    vector u i = vector v (σ i) := by
  symm
  apply vector_eq.mpr
  have hh := projective h i
  rw [permute] at hh
  exact hh

end FiniteHilbert.BinaryForms.Marked
