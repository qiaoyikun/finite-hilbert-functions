import FiniteHilbert.LawMinorMap

/-! Apply the subspace test directly to the output of one product. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module LinearMap
namespace FiniteHilbert.SymSq.Fixed

open Minors
variable {n q k : ℕ} {A B C : Projection n q}

def readProduct (q : ℕ) (x y : Vec n) : Law (n+q) →ₗ[ℂ] Vec q where
  toFun b := back n q (b (left n q x) (left n q y))
  map_add' b c := by simp
  map_smul' t b := by simp

theorem read_product (A : Projection n q) (x y : Vec n) :
    readProduct q x y (law A) = tensor A x y := by
  change back n q (law A (left n q x) (left n q y)) = _
  rw [law_tensor,front_left,front_left,back_right]

theorem Limit.range_le (h : Limit A B) : LinearMap.range B ≤ LinearMap.range A := by
  have hs (x y : Vec n) : tensor B x y ∈ LinearMap.range A := by
    rw [← read_product]
    apply (PolyValue.linear (readProduct q x y)).closure h
    rintro _ ⟨f,rfl⟩
    rw [read_product,tensor_pull,LinearMap.id_apply,tensor_apply]
    exact LinearMap.mem_range_self _ _
  have he : (LinearMap.range A).mkQ.comp B = 0 := by
    apply hom_ext
    intro x y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hs x y)
  rintro _ ⟨v,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun he v)

theorem Limit.surjective (h : Limit A B) (hb : Function.Surjective B) :
    Function.Surjective A := by
  rw [← LinearMap.range_eq_top] at hb ⊢
  exact top_unique (hb.symm.le.trans h.range_le)

end FiniteHilbert.SymSq.Fixed
