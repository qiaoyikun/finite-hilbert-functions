import FiniteHilbert.MomentInput

/-! A Boolean comparison with early termination as soon as one row disagrees. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

variable [DecidableEq K]
variable {M : Array K} {a c : ℕ → Array K}

open BinaryForms

variable {H : HilbertModality.HF} {v : Fin d → ℂ} {T : System d K}

def System.through (S T : System d K) (n : ℕ) : Bool :=
  let f := S.vectors
  let g := T.vectors
  (List.range (n+1)).all fun t ↦
    let a := S.image (project d f t)
    let b := T.image (project d g t)
    (List.range (d+1)).all fun j ↦ decide (Dense.get a j = Dense.get b j)

theorem System.through_iff (S T : System d K) (n : ℕ) :
    S.through T n = true ↔ ∀ t ≤ n, ∀ j ≤ d, S.data t j = T.data t j := by
  simp only [System.through,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,
    decide_eq_true_eq,System.data]

theorem Represents.through (h : Represents φ S u) (g : Represents φ T v)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) (hn : (signals (-v)).card * (d-1) ≤ n) :
    S.through T n = true ↔ D.map (-u) = D.map (-v) := by
  rw [System.through_iff,← valueAt_complete D hd hn]
  exact forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun j ↦
    forall_congr' fun hj ↦ by rw [← h.data _ hj,← g.data _ hj,φ.injective.eq_iff]

def System.same (S T : System d K) : Bool := S.through T (d*(d-1))

theorem Represents.same (h : Represents φ S u) (g : Represents φ T v)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    S.same T = true ↔ D.map (-u) = D.map (-v) := by
  rw [System.same,System.through_iff,← h.complete g D hd]
  simp only [φ.injective.eq_iff]

theorem same_monic (hd : 2 ≤ d) (φ : K →+* ℂ) (b c : ℕ → K) :
    let e := (monicSystem d b).same (monicSystem d c) = true
    (e ↔ atRelation hd (φ ∘ b) = atRelation hd (φ ∘ c)) ∧
    (e ↔ atOutput hd (φ ∘ b) = atOutput hd (φ ∘ c)) := by
  obtain ⟨u,hu,h₁,h₂⟩ := read_monic hd φ b
  obtain ⟨v,hv,g₁,g₂⟩ := read_monic hd φ c
  dsimp only
  rw [h₁,h₂,g₁,g₂]
  exact ⟨hu.same hv _ (by omega),hu.same hv _ (by omega)⟩

end FiniteHilbert.Moments
