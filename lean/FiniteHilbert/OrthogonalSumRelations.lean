import FiniteHilbert.KroneckerOrthogonal
import FiniteHilbert.OrthogonalRelations

/-! Split the common orthogonal complement across the two summands. -/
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
variable {p : ℕ}

theorem sum_perp (u : U × V) : u ∈ rowPerp (orth F G) p ↔
    u.1 ∈ rowPerp F p ∧ u.2 ∈ rowPerp G p := by
  constructor
  · intro h
    constructor
    · intro j hj x hx i
      have hm : (fun i ↦ (x i,(0 : V))) ∈ relations (orth F G) j :=
        (orth_relations _).mpr ⟨hx,(relations G j).zero_mem⟩
      simpa only [orth_apply,map_zero,add_zero] using h j hj _ hm i
    intro j hj x hx i
    have hm : (fun i ↦ ((0 : U),x i)) ∈ relations (orth F G) j :=
      (orth_relations _).mpr ⟨(relations F j).zero_mem,hx⟩
    simpa only [orth_apply,map_zero,zero_add] using h j hj _ hm i
  rintro ⟨h₁,h₂⟩ j hj x hx i
  obtain ⟨hv,hw⟩ := (orth_relations _).mp hx
  rw [orth_apply,h₁ j hj _ hv i,h₂ j hj _ hw i,add_zero]

theorem sum_perp_eq (F : PairMap U) (G : PairMap V) (p : ℕ) :
    rowPerp (orth F G) p = (rowPerp F p).prod (rowPerp G p) :=
  Submodule.ext fun u ↦ sum_perp u

end FiniteHilbert.Segre.Kronecker
