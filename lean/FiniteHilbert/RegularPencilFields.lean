import FiniteHilbert.CyclicModuliFields

/-! The closed class field and parameter count of any regular pencil are read from its determinant. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {D : BinaryForms.Diagram H n}
variable (hD : BinaryForms.Marked.Equivariant D) (hn : 2 ≤ n)
variable (k : Subfield ℂ)

include hD

omit hD in
theorem closed_under_specialization (hy : y ∉ SingularPencil.locus n) (h : y ≤ x) :
    classField k y ≤ classField k x := by
  have fixed : FixedFamily (classField k x) ∅ (regularBelow x) := by
    intro σ hσ a ha
    have hl := (twistOrder σ _).monotone ha.1
    rw [hσ.classField_fixed] at hl
    exact ⟨hl,twisted_regular σ ha.2⟩
  exact (relative_zero_iff k x y).mp
    (fixed.zero_of_finite (regular_finite x) ⟨h,hy⟩)

theorem regular_field (a : RegularClasses n) :
    classField k a.val = classField k (detMap D hn a) := by
  apply le_antisymm
  · exact (closed_under_specialization k a.property
      (show a.val ≤ liftClass D hn (detMap D hn a) from
        (connection D hn a _).mp le_rfl)).trans_eq (lift_field hD hn k _)
  rw [← at_regular D hn a]
  exact field_of_equivariant (fun σ _ ↦ twisted_value σ hD hn) _

theorem regular_count (a : RegularClasses n) :
    count k a.val = count k (detMap D hn a) :=
  count_eq_of_field (regular_field hD hn k a)

theorem count_from_roots (hx : Represents L x) (hu : Roots L u) :
    count k x = count k (D.map u) := by
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  have he := regular_count hD hn k ⟨x,hx.regular⟩
  rwa [detMap_apply D hn (x := ⟨x,hx.regular⟩) hx hu] at he

end FiniteHilbert.Segre.Determinants
