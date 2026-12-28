import FiniteHilbert.OperatorRowTests
import FiniteHilbert.LeadingFrame
import FiniteHilbert.FrameSpectrum

/-! A row frame attaining all minimum orders at once. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

def multiples (q : K[X]) : Submodule K K[X] :=
  (Ideal.span {q}).restrictScalars K

theorem mem_multiples (p q : K[X]) : p ∈ multiples q ↔ q ∣ p :=
  Ideal.mem_span_singleton

theorem joint_frame [Infinite K] (T : Op K n) (hk : k ≤ n) :
    ∃ v : Fin k → Fin n → K, ∃ d, DualFrame v d ∧
      ∀ t : K, ∀ r : ℕ, (∀ l, (X - C t)^r ∣ operatorMinor T v l) →
        ∀ (u : Fin k → Fin n → K) l, (X - C t)^r ∣ operatorMinor T u l := by
  classical
  let test (x : T.Eigenvalues × Fin (k+1)) := multiples ((X - C x.1.val)^x.2.val)
  let D := insert (ker (lcoeff K k)) (Finset.univ.image test)
  obtain ⟨v,hv⟩ := row_tests T k D
  have hf : ∃ d, DualFrame v d := by
    rw [frame_iff T]
    by_contra! h
    obtain ⟨u,d,hd⟩ := standard_frame K hk
    have he : (operatorMinor T u d).coeff k = 0 :=
      hv (ker (lcoeff K k)) (Finset.mem_insert_self ..) h u d
    rw [hd.top] at he
    exact one_ne_zero he
  obtain ⟨d,hd⟩ := hf
  refine ⟨v,d,hd,fun t r h u l ↦ ?_⟩
  by_cases hr : r = 0
  · simp [hr]
  obtain ⟨ht,hle⟩ := hd.spectrum (Nat.pos_of_ne_zero hr) h
  let x : T.Eigenvalues × Fin (k+1) := (⟨t,ht⟩,⟨r,Nat.lt_succ_of_le hle⟩)
  have hx : test x ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem test (Finset.mem_univ x))
  apply (mem_multiples _ _).mp
  exact hv (test x) hx (fun b ↦ (mem_multiples _ _).mpr (h b)) u l

end FiniteHilbert.PencilIndex
