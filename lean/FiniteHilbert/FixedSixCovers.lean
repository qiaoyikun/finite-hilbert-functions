import FiniteHilbert.FixedHasseRule

/-! Two covers at size six, one creating a new block and one balancing existing lengths. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

theorem six_split {A B : Projection 6 2} {a : ℂ}
    (ha : Has A [(a,4),(a,2)]) (hb : Has B [(a,4),(a,1),(a,1)]) : Covers A B := by
  apply (covers_iff ha hb).mpr
  refine ⟨a,0,2,[(a,4)],by decide,Or.inl rfl,?_,?_⟩
  · exact List.Perm.swap _ _ _
  exact (List.Perm.swap (a,1) (a,4) [(a,1)]).trans
    ((List.Perm.swap (a,1) (a,4) []).cons (a,1))

theorem six_balance {A B : Projection 6 2} {a : ℂ}
    (ha : Has A [(a,4),(a,2)]) (hb : Has B [(a,3),(a,3)]) : Covers A B := by
  apply (covers_iff ha hb).mpr
  exact ⟨a,2,4,[],by decide,Or.inl rfl,List.Perm.refl _,List.Perm.refl _⟩

end FiniteHilbert.SymSq.Fixed
