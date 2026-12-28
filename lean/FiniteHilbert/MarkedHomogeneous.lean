import FiniteHilbert.MarkedDiagram
import FiniteHilbert.BinaryFormFields

/-! Homogenizing a single marked vector gives a representative in either diagram. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

open FiniteHilbert.Dense FiniteHilbert.Presentation

theorem exhibits_cast {L : HF} (h : Shape (two L) 1)
    (hh : ∀ u, fiberDimension (algebra h u) = min 3 (distinct u)) (e : deg L = d)
    (u : Vec d) (a : ℂ) :
    Exhibits h (polynomial u a) ((cast (congrArg (Diagram (two L)) e) (fromShape h hh)).map u) := by
  subst d
  exact exhibits h u a

variable (hd : 2 ≤ d)

theorem exhibits_relation (u : Vec d) (i : Fin d) :
    Exhibits (single hd) (polynomial u (u i)) ((relationDiagram hd).map u) :=
  exhibits_cast (single hd) (fiber_algebra hd) (deg_suffix hd) u (u i)

def entries (x : Vec (d+1)) (j : ℕ) : ℂ :=
  x ⟨d-j,Nat.lt_succ_of_le (Nat.sub_le d j)⟩ / d.choose j

include hd in
theorem read_entry (x : Vec (d+1)) {j : ℕ} (hj : j ≤ d) :
    (dehom (suffix d) (full (suffix d) (entries x))).coeff j = x ⟨j,by omega⟩ := by
  have he := full_entry (L := suffix d) (entries x)
    (q := d-j) (by rw [deg_suffix hd]; omega)
  rw [deg_suffix hd,Nat.sub_sub_self hj,weight,entries,
    mul_div_cancel₀ _ (choose_ne (Nat.sub_le _ _))] at he
  exact he.trans (congrArg x (Fin.ext (Nat.sub_sub_self hj)))

theorem realizes_at (u : Vec d) (a : ℂ) :
    ∃ hb, atForm hd (entries (normalize d (polynomial u a))) hb = (relationDiagram hd).map u := by
  obtain ⟨f,hf,he,ha⟩ := (exhibits_cast (single hd) (fiber_algebra hd) (deg_suffix hd) u a).pull (canonical_affine (bound u _))
  have hh : f = full (suffix d) (entries (normalize d (polynomial u a))) := by
    apply dehom_injective
    ext j
    by_cases hj : j ≤ d
    · rw [read_entry hd _ hj,he,expand_coeff,if_pos hj]
      rfl
    have h (w : Form (suffix d)) := coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (dehom_le w) (by rw [deg_suffix hd]; exact lt_of_not_ge hj : deg (suffix d) < j))
    rw [h,h]
  subst f
  exact ⟨hf,ha⟩

theorem realizes (u : Vec d) (i : Fin d) :
    ∃ hb, atForm hd (entries (vector u i)) hb = (relationDiagram hd).map u :=
  realizes_at hd u (u i)

theorem models_at (u : Vec d) (a : ℂ) (k : Subfield ℂ)
    (h : Set.range (normalize d (polynomial u a)) ⊆ k) :
    Descent.HasForm k ((relationDiagram hd).map u) ∧
    Descent.HasForm k ((outputDiagram hd).map u) := by
  obtain ⟨hb,he⟩ := realizes_at hd u a
  rw [output_vertex,← he]
  exact forms_of_full hd k hb (fun _ _ ↦ k.div_mem (h (Set.mem_range_self _)) (natCast_mem k _))

theorem models (u : Vec d) (i : Fin d) (k : Subfield ℂ) (h : Set.range (vector u i) ⊆ k) :
    Descent.HasForm k ((relationDiagram hd).map u) ∧
    Descent.HasForm k ((outputDiagram hd).map u) :=
  models_at hd u (u i) k h

end FiniteHilbert.BinaryForms.Marked
