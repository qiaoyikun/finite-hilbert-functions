import FiniteHilbert.MergedFamily

/-! A fixed choice of coordinates works throughout the family. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.RegularPencil FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n d : ℕ} {L M : Blocks ℂ} {P : Pair V} {Q : Pair W}
variable {F : Vec n → Pair V} {G : Vec n → Pair W} {ι : ℂ → Fin n}
variable {rows : List (Blocks ℂ)}

theorem Ranked.projections (hr : Ranked rows) (hd : size rows.flatten = n)
    (ι : ℂ → Fin n) :
    ∃ A : Vec n → Projection n 2,
      (∀ x y i, PolyOn id (fun v ↦ tensor (A v) x y i)) ∧
      ∀ v, ∃ h : Regular (tensor (A v)) first, Records (op h) (joined rows (v ∘ ι)) := by
  obtain ⟨U,hu,hmu,hdu,F,hf,hc⟩ := hr.family ι
  have he : finrank ℂ (Vec n) = finrank ℂ U := by
    rw [← (hc 0).dim,hr.joined_size,hd]
    simp [Vec]
  let e := LinearEquiv.ofFinrankEq _ _ he
  exact ⟨fun v ↦ (F v).projection e,hf.standard e,fun v ↦ (hc v).standard e⟩

end FiniteHilbert.Segre.Collision
