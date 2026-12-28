import FiniteHilbert.PacketClassification

/-! An executable complete invariant with a separable equation and marked models. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}

variable {L : Type*} [Field L] [DecidableEq L] {ψ : L →+* ℂ}
  {U : System d L} {t : ℕ} {H : HilbertModality.HF}

def System.mixedRows (S : System d K) (f : Cached (Array K)) (t : ℕ) : ℕ → ℕ → K :=
  let x := project d f t
  fun k ↦
    let y := S.pow x k
    fun j ↦ if j = 0 then S.trace y else S.trace (S.mul y (f (j-1)))

def System.model (S : System d K) : ℕ × Grid K :=
  let f := S.vectors
  let t := (S.select f).1
  let eq := (S.row f t).equation
  (t,pack d eq.1 (get eq.2) (S.mixedRows f t))

theorem Represents.mixedRows (h : Represents φ S u) (t k : ℕ) (hj : j ≤ d) :
    φ (S.mixedRows S.vectors t k j) = traces (-u) t k j := by
  have hx (i) : val d φ (u i) (Moments.project d S.vectors t) = sample (-u) t i :=
    congrFun (h.project t) i
  cases j with
  | zero =>
    simp only [System.mixedRows,ite_true,h.trace,h.pow,hx,traces,mixed,weight,mul_one]
  | succ j =>
    simp only [System.mixedRows,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,h.trace,h.mul,
      h.pow,hx,traces,mixed,weight]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h.vectors i ⟨j,by omega⟩,← signal_coeff]

theorem Represents.packet (h : Represents φ S u) :
    send φ S.model.2 = Moments.packet (-u) S.choice := by
  change send φ (pack d S.resolve.degree (get S.resolve.coeffs)
    (S.mixedRows S.vectors S.choice)) = _
  obtain ⟨_,_,_,_,he,hr⟩ := h.resolves
  change _ = pack d (rootsAt (-u) S.resolve.point).natDegree
    (rootsAt (-u) S.resolve.point).coeff (traces (-u) S.choice)
  rw [he]
  exact send_pack φ (fun r hr' ↦ hr.coeff r hr') (fun k _ _ hj ↦ h.mixedRows _ k hj)

theorem Represents.least (h : Represents φ S u) : First (-u) S.choice :=
  ⟨h.separates,fun _ ht ↦ h.first ht⟩

theorem Represents.model (h : Represents φ S u) (g : Represents ψ U v)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    send φ S.model.2 = send ψ U.model.2 ↔ D.map (-u) = D.map (-v) := by
  rw [h.packet,g.packet]
  exact packet_complete D hd h.least g.least

end FiniteHilbert.Moments
