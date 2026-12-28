import FiniteHilbert.MergedGeometricMultiplicity
import FiniteHilbert.OneRootLayer
import FiniteHilbert.RecoverPartitions

/-! Merge all roots to obtain the greatest one-root specialization of a regular class. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Collision Deformation
open scoped Classical
variable {n r : ℕ} {x y : Classes [1,n,2]} {u v : Classes [1,r,2]}
  {L : List ℕ} {P : Blocks ℂ} {rows : List (Blocks ℂ)}

theorem one_root_merge (hr : Ranked rows) (hx : Represents rows.flatten x) :
    ∃ p : NonColumn n, Represents (joined rows (fun _ ↦ (0 : ℂ))) (oneNode p) ∧
      oneNode p ≤ x ∧ ∀ t : NonColumn n, oneNode t ≤ x ↔ oneNode t ≤ oneNode p := by
  let f := fun _ : ℂ ↦ (0 : ℂ)
  have hd := (hr.joined_size f).trans hx.properties.2
  obtain ⟨z,hz⟩ := (admissible_iff hd).mp ((merge_admissible hr f).mpr hx.properties.1)
  obtain ⟨p,rfl⟩ := recover_one (a := 0) hz (fun t ↦ by
    rw [joined_total,constant_length,hx.properties.2])
  have hl : oneNode p ≤ x := (hr.regular_iff (.refl _) hx hz).mpr
    ⟨f,.inr ⟨0,0,0,by funext t; simp [BinaryForms.exception,f]⟩,fun _ _ ↦ le_rfl⟩
  refine ⟨p,hz,hl,fun t ↦ ?_⟩
  obtain ⟨R,hR,ht,he,_⟩ := one_model t
  have hc : (rootsOf R.flatten).card = 1 := by simp [he]
  rw [hr.single_iff hR hx ht hc,(hr.merge f).single_iff hR hz ht hc,hr.merge_tails]

theorem greatest_one_root (hx : x ∉ SingularPencil.locus n) :
    ∃! p : NonColumn n, oneNode p ≤ x ∧ ∀ t : NonColumn n, oneNode t ≤ x → oneNode t ≤ oneNode p := by
  obtain ⟨_,hp⟩ := (Segre.regular_iff x).mp hx
  obtain ⟨_,hr,he⟩ := sorted_model hp
  obtain ⟨p,_,hl,hm⟩ := one_root_merge hr he
  exact ⟨p,⟨hl,fun t ↦ (hm t).mp⟩,fun q hq ↦ one_injective n
    (le_antisymm ((hm q).mp hq.1) (hq.2 p hl))⟩

end FiniteHilbert.Segre.Kronecker
