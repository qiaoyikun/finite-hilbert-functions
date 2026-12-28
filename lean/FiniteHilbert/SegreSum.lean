import FiniteHilbert.SegreUnique
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Orthogonal sums concatenate block lists. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {L M : Blocks K}

theorem shift_prod (T : End K U) (S : End K V) (t : K) (j : ℕ) :
    shift (T.prodMap S) t ^ j = (shift T t ^ j).prodMap (shift S t ^ j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',ih,pow_succ',pow_succ']
    rfl

def prodSpace (P : Submodule K U) (Q : Submodule K V) :
    ↥(P.prod Q) ≃ₗ[K] (P × Q) where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun y := ⟨(y.1.val,y.2.val),⟨y.1.property,y.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem Records.prod (h : Records T L) (k : Records S M) :
    Records (T.prodMap S) (L ++ M) := by
  refine ⟨(valid_append ..).mpr ⟨h.pos,k.pos⟩,?_,fun t j ↦ ?_⟩
  · rw [size_append,h.dim,k.dim,finrank_prod]
  rw [profile_append,shift_prod,ker_prodMap,(prodSpace _ _).finrank_eq,
    finrank_prod,h.eqn,k.eqn]

theorem Records.transfer (h : Records T L) (he : Similar T S) : Records S L := by
  have hd : finrank K U = finrank K V := by
    obtain ⟨e,_⟩ := he
    exact e.finrank_eq
  refine ⟨h.pos,h.dim.trans hd,fun t j ↦ ?_⟩
  have heq := h.balance t j
  rw [he.ranks_eq,h.dim,hd] at heq
  exact Nat.add_left_cancel (heq.trans (shift S t ^ j).finrank_range_add_finrank_ker.symm)

end FiniteHilbert.Segre
