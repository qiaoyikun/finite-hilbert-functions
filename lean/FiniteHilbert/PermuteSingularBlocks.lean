import FiniteHilbert.AdjoinKroneckerBlock

/-! The order in which blocks are removed has no effect on the decomposition. -/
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

theorem swap_orth (F : PairMap U) (G : PairMap V) (D : PairMap W) :
    Congruent (orth F (orth G D)) (orth G (orth F D)) := by
  let e : (U × V × W) ≃ₗ[ℂ] V × U × W :=
    { toFun x := (x.2.1,x.1,x.2.2)
      invFun y := (y.2.1,y.1,y.2.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact ⟨e,fun x y ↦ add_left_comm _ _ _⟩

theorem swap_blocks (ha : SplitBlock A k B) (hb : SplitBlock B j H) :
    ∃ C : Projection (r + 2*k+1) 2, SplitBlock A j C ∧ SplitBlock C k H := by
  obtain ⟨C,hc⟩ := add_block (k := k) H rfl
  refine ⟨C,split_iff.mpr ?_,hc⟩
  exact (((split_iff.mp ha).trans ((Congruent.refl _).sum (split_iff.mp hb))).trans
    (swap_orth _ _ _)).trans ((Congruent.refl _).sum (split_iff.mp hc).symm)

theorem permute (h : Compression.Decomposition A L H) (hp : L.Perm M) :
    Compression.Decomposition A M H := by
  induction hp generalizing n with
  | nil => exact h
  | cons k _ ih =>
    cases h with
    | step hk hr => exact .step hk (ih hr)
  | swap j k L =>
    cases h with
    | step hk hr =>
      cases hr with
      | step hj hs =>
        obtain ⟨C,ha,hc⟩ := swap_blocks hk hj
        exact .step ha (.step hc hs)
  | trans _ _ ih ih' => exact ih' (ih h)

end FiniteHilbert.Segre.Kronecker
