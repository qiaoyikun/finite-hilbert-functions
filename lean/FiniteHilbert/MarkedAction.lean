import FiniteHilbert.PacketExistence
import FiniteHilbert.MarkedDescent

/-! The action on the scalar roots is the action on normalized markings. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
open HilbertModality hiding X
namespace FiniteHilbert.Moments
open Parameters Descent
variable {d t m : ℕ} {u : Vec d} {i j : Fin d} {z : ℂ} {k L : Subfield ℂ}

variable {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}

theorem sample_of_vector (t : ℕ) (he : σ ∘ Marked.vector u i = Marked.vector u j) :
    σ (sample u t i) = sample u t j := by
  have hs (l) : (signal u l).natDegree < d+1 := by have := signal_degree u l; omega
  unfold sample
  rw [eval_eq_sum_range' (hs i),eval_eq_sum_range' (hs j),map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  let r : Fin (d+1) := ⟨a,Finset.mem_range.mp ha⟩
  rw [map_mul,map_pow,map_natCast,signal_coeff u i r,signal_coeff u j r]
  exact congrArg (· * (t : ℂ)^a) (congrFun he r)

theorem marked_subset (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (i : Fin d) :
    conjugates L (Marked.vector u i) ⊆ (Marked.vectors u (· = mult u i) : Set (Vec (d+1))) := by
  rintro _ ⟨σ,hs,rfl⟩
  exact Marked.conjugates_subset hd k (P := (· = mult u i)) (i := i) rfl
    ⟨σ,⟨fun z hz ↦ hs.1 z (hL hz),hs.2⟩,rfl⟩

theorem sample_action (ht : Separates u t)
    (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (hs : Fixes L ∅ σ) :
    σ (sample u t i) = sample u t j ↔ σ ∘ Marked.vector u i = Marked.vector u j := by
  refine ⟨fun he ↦ ?_,sample_of_vector t⟩
  obtain ⟨l,_,hl⟩ := Marked.mem_vectors.mp (marked_subset hL i ⟨σ,hs,rfl⟩)
  exact hl.symm.trans ((separates_iff ht l j).mp ((sample_of_vector t hl.symm).symm.trans he))

end FiniteHilbert.Moments
