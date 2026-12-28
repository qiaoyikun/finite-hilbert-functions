import FiniteHilbert.PathsFrom
import FiniteHilbert.FlagLengths
import FiniteHilbert.ChainParameters
import FiniteHilbert.JointImage
import FiniteHilbert.TupleRanks

/-!
# A bound for the joint parameters of all vertices along a path
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}

open Flags

variable {d δ : ℕ} {a : Classes H} {x : Fin (d+1) → Classes H}

theorem extended_image (x : Fin (d+1) → Classes H) :
    extendPath x '' Set.Iic d = Set.range x := by
  ext y
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨i.val,Nat.le_of_lt_succ i.isLt,extendPath_val x i⟩

theorem extended_step (hc : ∀ i : Fin d, x i.castSucc ⋖ x i.succ) :
    ∀ i < d, extendPath x i < extendPath x (i+1) := by
  intro i hi
  let u : Fin d := ⟨i,hi⟩
  change extendPath x u.castSucc.val < extendPath x u.succ.val
  rw [extendPath_val,extendPath_val]
  exact (hc u).lt

theorem path_bound (k : Subfield ℂ) (h : x ∈ pathsFrom a d δ) :
    parameters (classField k a) x + d ≤ δ := by
  obtain ⟨⟨hc,hd⟩,ha⟩ := h
  have hu := chain_relative_bound k (extendPath x) d (extended_step hc)
  have h0 : extendPath x 0 = x 0 := extendPath_val x 0
  have h1 : extendPath x d = x (Fin.last d) := extendPath_val x (Fin.last d)
  have hi := jointRank_image (classField k a) id (extendPath x) (Set.finite_Iic d)
  rw [Function.id_comp,extended_image,jointRank_range] at hi
  rw [h0,h1,ha,← hi] at hu
  rw [ha] at hd
  unfold parameters
  omega


/-- A single bound on all finite path counts at fixed Hilbert function.
It is independent of the source, the length and the dimension drop. -/
theorem uniform_path_bound (H : HF) :
    ∃ N : ℕ, ∀ (a : Classes H) d δ, (pathsFrom a d δ).Finite →
      (pathsFrom a d δ).ncard ≤ N := by
  choose m hm using fun d δ ↦ anchored_bound (testable_drop H d δ) (Fin.last d)
  obtain ⟨J,hJ⟩ := (dimensions_finite H).bddAbove
  obtain ⟨N,hN⟩ := (((Set.finite_Iic J).prod (Set.finite_Iic J)).image
    (fun p : ℕ × ℕ ↦ m p.1 p.2)).bddAbove
  refine ⟨N,fun a d δ h ↦ ?_⟩
  rcases (pathsFrom a d δ).eq_empty_or_nonempty with e | ⟨x,hx⟩
  · rw [e,Set.ncard_empty]
    exact Nat.zero_le _
  have hb := chain_bound (extendPath x) d (extended_step hx.1.1)
  have h0 : extendPath x 0 = x 0 := extendPath_val x 0
  have h1 : extendPath x d = x (Fin.last d) := extendPath_val x (Fin.last d)
  rw [h0,h1,← hx.1.2] at hb
  have hj : orbitDimension (x (Fin.last d)) ≤ J := hJ (Set.mem_range_self _)
  rw [← hx.1.2] at hj
  exact (hm d δ a h).trans (hN ⟨(d,δ),⟨show d ≤ J by omega,show δ ≤ J by omega⟩,rfl⟩)

end FiniteHilbert.Diagrams
