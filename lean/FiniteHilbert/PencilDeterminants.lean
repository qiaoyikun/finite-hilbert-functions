import FiniteHilbert.PencilDetLimit
import FiniteHilbert.SegreClassification

/-! Reading the determinant on the regular locus in every size. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre

variable {n : ℕ} {L : Blocks ℂ}

def expanded (L : Blocks ℂ) := L.flatMap (fun x ↦ List.replicate x.2 x.1)

theorem expanded_length (L : Blocks ℂ) : (expanded L).length = size L := by
  simp [expanded,List.length_flatMap,size]

theorem expanded_product (L : Blocks ℂ) (r s : ℂ) :
    product L r s = ((expanded L).map fun x ↦ r+s*x).prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change (r+s*x.1)^x.2 * product L r s = _
    rw [ih]
    simp [expanded,List.map_replicate]

theorem roots_exist (hl : size L = n) : ∃ u : Vec n, Roots L u := by
  rw [← expanded_length] at hl
  subst n
  refine ⟨(expanded L).get,fun r s ↦ ?_⟩
  rw [expanded_product,← List.prod_ofFn]
  exact congrArg List.prod (by
    simpa only [List.ofFn_get] using List.map_ofFn (expanded L).get (fun x ↦ r+s*x))

theorem Represents.roots {x : Classes [1,n,2]} (hx : Represents L x) : ∃ u : Vec n, Roots L u := by
  obtain ⟨A,h,_,hr⟩ := hx
  exact roots_exist (by simpa [Vec] using hr.dim)

variable {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

theorem has_roots (x : RegularClasses n) :
    ∃ u : Vec n, ∃ M, Represents M x.val ∧ Roots M u := by
  obtain ⟨M,h⟩ := (regular_iff _).mp x.property
  obtain ⟨u,hu⟩ := h.roots
  exact ⟨u,M,h,hu⟩

def detMap (_hn : 2 ≤ n) : RegularClasses n →o Classes H where
  toFun x := D.map (has_roots x).choose
  monotone' := by
    intro x y h
    obtain ⟨_,hx,hu⟩ := (has_roots x).choose_spec
    obtain ⟨_,hy,hv⟩ := (has_roots y).choose_spec
    exact roots_le D hy hx hv hu _hn h

theorem detMap_apply {x : RegularClasses n} {u : Vec n}
    (h : Represents L x.val) (hu : Roots L u) : detMap D hn x = D.map u := by
  obtain ⟨_,hx,hv⟩ := (has_roots x).choose_spec
  exact le_antisymm (roots_le D h hx hu hv hn le_rfl) (roots_le D hx h hv hu hn le_rfl)

end FiniteHilbert.Segre
