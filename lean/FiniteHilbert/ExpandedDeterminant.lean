import FiniteHilbert.PencilDeterminants
import FiniteHilbert.SegreScore

/-! Identify the unordered roots of the determinant with the expanded record. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

open Polynomial

theorem expanded_count (L : Blocks ℂ) (t : ℂ) :
    (expanded L).count t = total L t := by
  induction L with
  | nil => simp [expanded]
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    change (List.replicate m a ++ expanded L).count t = _
    simp [List.count_replicate,ih]

theorem expanded_perm : (expanded L).Perm (expanded M) ↔ total L = total M := by
  simp only [List.perm_iff_count,expanded_count,funext_iff]

private theorem product_perm {U V : List ℂ}
    (h : ∀ r : ℂ, (U.map fun a ↦ r-a).prod = (V.map fun a ↦ r-a).prod) : U.Perm V := by
  apply Multiset.coe_eq_coe.mp
  let p (s : List ℂ) := ((s : Multiset ℂ).map fun a ↦ Polynomial.X - C a).prod
  have he : p U = p V := by
    apply Polynomial.funext
    intro r
    simpa [p,eval_list_prod,Function.comp_def] using h r
  have hr (s : List ℂ) : (p s).roots = (s : Multiset ℂ) :=
    roots_multiset_prod_X_sub_C _
  rw [← hr U,he,hr]

theorem roots_iff : Roots L u ↔ (expanded L).Perm (List.ofFn u) := by
  constructor
  · intro hu
    apply product_perm
    intro r
    have h := hu r (-1)
    rw [expanded_product] at h
    simpa [List.map_ofFn,List.prod_ofFn,Function.comp_def,sub_eq_add_neg] using h
  intro hp r s
  rw [expanded_product,(hp.map _).prod_eq,List.map_ofFn,List.prod_ofFn]
  rfl

theorem roots_transfer (hu : Roots L u) : Roots M u ↔ total M = total L := by
  rw [roots_iff,← expanded_perm]
  exact ⟨fun h ↦ h.trans (roots_iff.mp hu).symm,fun h ↦ h.trans (roots_iff.mp hu)⟩

end FiniteHilbert.Segre.Determinants
