import FiniteHilbert.StretchRealization

/-! The orbit dimensions of stretched algebras. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Stretch

variable {s n m d : ℕ}

theorem derivation_dim (g : Frame s m d) (r : ℕ) (hs : 1 ≤ s) :
    derivationDim (law g r) + (m+1).choose 2 = d + m + m^2 + (m-r+1).choose 2 := by
  letI := Module.Free.of_divisionRing ℂ (Vec m →ₗ[ℂ] ℂ)
  letI := Module.Free.of_divisionRing ℂ ↥(SymSq.skew m r)
  letI := Module.Free.of_divisionRing ℂ ((Vec m →ₗ[ℂ] ℂ) × ↥(SymSq.skew m r))
  rw [derivationDim,(derivationEquiv g r hs).finrank_eq,finrank_prod,finrank_prod,
    finrank_linearMap,finrank_self,mul_one,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin]
  have := SymSq.skew_dim m r
  omega

theorem dimension (hn : 1 ≤ n) (hs : 1 ≤ s) (i : Fin n) :
    Presentation.fiberDimension (diagram hn hs i) + (n-i.val).choose 2 =
      (n-1)*s + n.choose 2 := by
  let g := (frame_exists hn hs).choose
  have h : law g i.val ∈ X (hilbert n s) := (frame_exists hn hs).choose_spec i.val
  have he : law g i.val ∈ orbit (diagram hn hs i) :=
    (eq_ofLaw_iff _ (⟨law g i.val,h⟩ : Locus (hilbert n s))).mp rfl
  have ha := (class_dimensions (diagram hn hs i) _ he).2
  have hd := derivation_dim g i.val hs
  have hr : radicalDim (hilbert n s) = n+s := by
    simp [radicalDim,hilbert,block,List.sum_replicate]
  have hc : n*(n+s) = (n-1)*s + (n+s+(n-1)+(n-1)^2) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hk,Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  conv at ha => rhs; rw [show embDim (hilbert n s) = n by rfl,hr,hc]
  conv at hd => rhs; rw [hr]
  rw [show n-1+1 = n by omega,show n-1-i.val+1 = n-i.val by omega] at hd
  omega

end FiniteHilbert.Stretch
