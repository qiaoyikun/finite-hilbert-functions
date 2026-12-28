import FiniteHilbert.FreeKernelRows

/-! Choose the first failure of simultaneous independence on a fixed grid. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

def nodes (k : ℕ) : Vec k := fun i ↦ i.val

theorem nodes_injective (k : ℕ) : Function.Injective (nodes k) :=
  fun _ _ he ↦ Fin.ext (Nat.cast_injective (R := ℂ) he)

theorem nodes_spare (i : Fin k) : (k : ℂ) ≠ nodes k i :=
  fun he ↦ (Nat.ne_of_gt i.isLt) (Nat.cast_injective (R := ℂ) he)

structure RowRelation (B : Projection n 2) (t : Vec k) (d : ℂ)
    (ξ : Fin k → Vec n) (z : Vec n) : Prop where
  row : ∀ i, member (tensor B) (atSlope (t i)) (ξ i) = 0
  last : member (tensor B) (atSlope d) z = 0
  nonzero : z ≠ 0
  relation : member (tensor B) first ((∑ i, ξ i) + z) = 0

theorem first_dependency (ex : ∃ r, ¬ FreeRows B (nodes r)) :
    ∃ (k : ℕ) (ξ : Fin k → Vec n) (z : Vec n),
      FreeRows B (nodes k) ∧ RowRelation B (nodes k) k ξ z := by
  classical
  have hn := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero =>
    rw [he] at hn
    exact (hn (empty_free B _)).elim
  | succ k =>
    have h : FreeRows B (nodes k) := by
      by_contra he'
      have hm := Nat.find_min' ex he'
      omega
    rw [he] at hn
    unfold FreeRows at hn
    push_neg at hn
    obtain ⟨x,hx,hr,i,hi⟩ := hn
    rw [Fin.sum_univ_castSucc] at hr
    refine ⟨k,fun j ↦ x j.castSucc,x (Fin.last k),h,fun j ↦ hx j.castSucc,
      hx (Fin.last k),?_,hr⟩
    intro hl
    rw [hl,add_zero] at hr
    have hz := h (fun j ↦ x j.castSucc) (fun j ↦ hx j.castSucc) hr
    exact hi (Fin.lastCases hl hz i)

theorem first_relation (hs : SingularPencil.Singular B) :
    ∃ (k : ℕ) (ξ : Fin k → Vec n) (z : Vec n),
      FreeRows B (nodes k) ∧ RowRelation B (nodes k) k ξ z := by
  refine first_dependency ⟨finrank ℂ (Dual ℂ (Vec n)) + 1,fun h ↦ ?_⟩
  exact Nat.not_succ_le_self _ (h.bound hs)

end FiniteHilbert.Segre.Compression
