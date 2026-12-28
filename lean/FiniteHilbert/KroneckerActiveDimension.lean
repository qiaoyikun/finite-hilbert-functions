import FiniteHilbert.KroneckerClassCriterion

/-! Identify the common radical and count inactive generators. -/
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

theorem first_defect (F : PairMap U) : defect F 1 = finrank ℂ (LinearMap.ker F) := by
  refine subspace_dim (LinearEquiv.funUnique (Fin 1) ℂ U) fun x ↦ ?_
  rw [mem_relations,Fin.forall_fin_one,Fin.sum_univ_one,LinearMap.mem_ker]
  change _ ↔ F (x 0) = 0
  constructor
  · rintro ⟨h,g⟩
    refine LinearMap.ext fun y ↦ split_rows (DFunLike.congr_fun g y) ?_
    have he := (member_zero _).mp h y
    simp only [atSlope_apply,nodes,Fin.val_zero,Nat.cast_zero,zero_mul,sub_zero] at he
    exact he
  intro h
  simp only [member_zero,h,LinearMap.zero_apply,map_zero,implies_true,and_self]

theorem radical_count (h : Compression.Decomposition A L H) :
    finrank ℂ (LinearMap.ker (tensor A)) = L.count 0 := by
  rw [← first_defect,multiplicity h,show 0-1 = (0:ℕ) by decide,zero_defect h]
  simp

theorem Presents.active (h : Presents L H x) : activeDim x + L.count 0 = n := by
  obtain ⟨A,ha,h⟩ := h
  rw [active_rank ha,← radical_count h,LinearMap.finrank_range_add_finrank_ker]
  simp [Vec]

end FiniteHilbert.Segre.Kronecker
