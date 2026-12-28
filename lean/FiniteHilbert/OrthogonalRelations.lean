import FiniteHilbert.TransportKroneckerRelations

/-! The relation invariant adds on orthogonal sums. -/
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

theorem orth_relations (x : Fin j → U × V) : x ∈ relations (orth F G) j ↔
    (fun i ↦ (x i).1) ∈ relations F j ∧ (fun i ↦ (x i).2) ∈ relations G j := by
  simp only [mem_relations,orth_kernel,Prod.fst_sum,Prod.snd_sum,forall_and]
  tauto

theorem orth_defect [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] :
    defect (orth F G) j = defect F j + defect G j := by
  let e : relations (orth F G) j ≃ₗ[ℂ] (relations F j × relations G j) :=
    { toFun x := (⟨fun i ↦ (x.val i).1,((orth_relations _).mp x.property).1⟩,
        ⟨fun i ↦ (x.val i).2,((orth_relations _).mp x.property).2⟩)
      invFun y := ⟨fun i ↦ (y.1.val i,y.2.val i),(orth_relations _).mpr
        ⟨y.1.property,y.2.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact e.finrank_eq.trans finrank_prod

theorem split_defect (h : SplitBlock A k H) (j : ℕ) :
    defect (tensor A) j = defect (block k) j + defect (tensor H) j := by
  rw [(split_iff.mp h).defect_eq,orth_defect]

end FiniteHilbert.Segre.Kronecker
