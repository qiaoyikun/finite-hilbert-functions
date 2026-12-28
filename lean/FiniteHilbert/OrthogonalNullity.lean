import FiniteHilbert.MemberTransport

/-! Compute every member nullity of a decomposed pencil. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

theorem orth_kernel (x : U × V) :
    member (orth F G) l x = 0 ↔ member F l x.1 = 0 ∧ member G l x.2 = 0 := by
  rw [member_zero,member_zero,member_zero]
  simp only [orth_apply,map_add]
  constructor
  · intro h
    exact ⟨fun u ↦ by simpa only [map_zero,add_zero] using h (u,0),
      fun v ↦ by simpa only [map_zero,zero_add] using h (0,v)⟩
  rintro ⟨hu,hv⟩ y
  rw [hu,hv,add_zero]

theorem orth_nullity [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] :
    nullity (orth F G) l = nullity F l + nullity G l := by
  let S := LinearMap.ker (member F l)
  let T := LinearMap.ker (member G l)
  let e : LinearMap.ker (member (orth F G) l) ≃ₗ[ℂ] S × T :=
    { toFun x := (⟨x.val.1,((orth_kernel _).mp x.property).1⟩,
        ⟨x.val.2,((orth_kernel _).mp x.property).2⟩)
      invFun y := ⟨(y.1.val,y.2.val),(orth_kernel _).mpr ⟨y.1.property,y.2.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact e.finrank_eq.trans finrank_prod

theorem split_nullity (h : SplitBlock A k H) (hl : l ≠ 0) :
    nullity (tensor A) l = 1 + nullity (tensor H) l := by
  rw [(split_iff.mp h).nullity_eq l,orth_nullity,block_nullity _ hl]

theorem total_nullity {L : List ℕ} (h : Compression.Decomposition A L H) (hl : l ≠ 0) :
    nullity (tensor A) l = L.length + nullity (tensor H) l := by
  induction h with
  | done => simp
  | step hk _ ih =>
    rw [split_nullity hk hl,ih,List.length_cons]
    omega

end FiniteHilbert.Segre.Kronecker
