import FiniteHilbert.DescendingProduct
import FiniteHilbert.DenseLayers
import FiniteHilbert.DensePolynomial

/-! Compute the degree and the ascending coefficients of the squarefree part. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n d j k r : ℕ}
variable {a b : ℕ → K} {p g q : ℂ[X]}

variable [DecidableEq K]

def distinctEquation (d : ℕ) (a : ℕ → K) : ℕ × Array K :=
  let b := get (gcdVector d a (diff d a))
  let m := last d b
  let r := d-m
  let c := divide r (descending d a) (descending m b)
  (r,save r (descending r (get c)))

theorem Reads.distinctEquation (ha : Reads φ d a p) (hp : p.Monic) (hd : p.natDegree = d) :
    let E := Dense.distinctEquation d a
    E.1 = p.roots.toFinset.card ∧
      Reads φ E.1 (get E.2) (distinctProduct p.roots.toFinset) := by
  obtain ⟨g,hg,h⟩ := gcdVector_correct ha (reads_diff ha)
  have hr := h.recover_degree hp
  have he : d-g.natDegree = (distinctProduct p.roots.toFinset).natDegree := by omega
  subst d
  simp only [Dense.distinctEquation,hg.last_eq,he]
  refine ⟨distinctProduct_degree _,Reads.save (read_ascending ?_ rfl)⟩
  intro i hi
  apply divide_spec (fun l _ ↦ ha.descending l)
    (fun l _ ↦ (hg.shrink hg.bound le_rfl).descending l) (h.reversed hp) _ hi
  rw [reflect_constant]
  exact leadingCoeff_ne_zero.mpr (h.nonzero hp.ne_zero)

end FiniteHilbert.Dense
