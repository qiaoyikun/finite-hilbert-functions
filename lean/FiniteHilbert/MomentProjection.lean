import FiniteHilbert.MomentVectors
import FiniteHilbert.MomentGrid

/-! Exact projections over the field of coefficients, without a root argument. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

variable [DecidableEq K]
variable {M : Array K} {a c : ℕ → Array K}

open BinaryForms

variable {H : HilbertModality.HF} {v : Fin d → ℂ} {T : System d K}

def project (d : ℕ) (a : ℕ → Array K) (t : ℕ) : Array K :=
  sum d (fun j ↦ scale d ((t : K)^j) (a j)) (d+1)

theorem Represents.project (h : Represents φ S u) (t : ℕ) :
    values φ u (project d S.vectors t) = sample (-u) t := by
  funext i
  have hd : 0 < d := by have := i.isLt; omega
  simp only [values,Moments.project,val_sum hd,sample,signal,Dense.expand,eval_finset_sum,eval_mul,
    eval_pow,eval_C,eval_X,RingHom.id_apply,val_scale,map_pow,map_natCast]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h.vectors i ⟨j,Finset.mem_range.mp hj⟩,mul_comm]
  rfl

def System.data (S : System d K) : ℕ → ℕ → K :=
  let f := S.vectors
  fun t ↦ Dense.get (S.image (project d f t))

theorem Represents.data (h : Represents φ S u) (t : ℕ) (hk : k ≤ d) :
    φ (S.data t k) = valueAt (-u) t k := by
  rw [System.data,h.image _ hk,h.project,valueAt]

variable {L : Type*} [Field L] [DecidableEq L] {ψ : L →+* ℂ} {U : System d L}

theorem Represents.complete (h : Represents φ S u) (g : Represents ψ U v)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    (∀ t ≤ d*(d-1), ∀ j ≤ d, φ (S.data t j) = ψ (U.data t j)) ↔
      D.map (-u) = D.map (-v) := by
  rw [← grid D hd]
  exact forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun j ↦
    forall_congr' fun hj ↦ by rw [h.data _ hj,g.data _ hj]

end FiniteHilbert.Moments
