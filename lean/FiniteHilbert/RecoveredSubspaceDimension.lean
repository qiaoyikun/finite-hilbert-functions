import FiniteHilbert.RecoverRegularResidual

/-! Compute the codimension of the simultaneous orthogonal complement. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}
variable {p : ℕ}

theorem split_perp_dimension [FiniteDimensional ℂ V] (hp : k+1 ≤ p) :
    finrank ℂ (rowPerp (orth (block k) G) p) = k+1 + finrank ℂ (rowPerp G p) := by
  let e : rowPerp (orth (block k) G) p ≃ₗ[ℂ] (Vec k × ℂ) × rowPerp G p :=
    { toFun x := (x.val.1.1,⟨x.val.2,((sum_perp _).mp x.property).2⟩)
      invFun y := ⟨((y.1,0),y.2.val),(sum_perp _).mpr
        ⟨(block_perp hp _).mpr rfl,y.2.property⟩⟩
      left_inv x := Subtype.ext (Prod.ext (Prod.ext rfl
        ((block_perp hp _).mp ((sum_perp _).mp x.property).1).symm) rfl)
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  simpa only [finrank_prod,Vec,finrank_pi,Fintype.card_fin,finrank_self] using e.finrank_eq

theorem perp_dimension (h : Compression.Decomposition A L H) (hp : n ≤ 2*p) :
    finrank ℂ (rowPerp (tensor A) p) + L.sum = n := by
  induction h with
  | done hr =>
    rw [regular_perp hr,finrank_top]
    simp only [List.sum_nil,add_zero,Vec,finrank_pi,Fintype.card_fin]
  | @step n m r k A B H L hk _ ih =>
    have := hk.dim
    obtain ⟨e,he⟩ := split_iff.mp hk
    have hi := ih (by omega)
    rw [subspace_dim e (S := rowPerp (tensor A) p)
      (T := rowPerp (orth (block k) (tensor B)) p) (perp_iff he),
      split_perp_dimension (by omega),List.sum_cons]
    omega

end FiniteHilbert.Segre.Kronecker
