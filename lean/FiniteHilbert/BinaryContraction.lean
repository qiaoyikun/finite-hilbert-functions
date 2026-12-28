import FiniteHilbert.BinaryIsomorphism
import FiniteHilbert.ProductFamilies
import FiniteHilbert.TerminalFamilies

/-!
# A family of linear factors gives a specialization of algebras
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

variable {d : ℕ}

/-- Ordered projective equivalence, allowing infinite coordinates on
the target side. -/
def Projective (u : Vec d) (x : Fin d → Vec 2) : Prop :=
  ∃ g : GL₂, ∀ i, ∃ c : ℂ, g (tip (u i)) = c • x i

theorem Projective.same {u : Vec (deg L)} {x : Fin (deg L) → Vec 2}
    (he : Projective u x) (hx : Terminal.product (two L) x ≠ 0) :
    algebra h u = h.point hx := by
  obtain ⟨g,hg⟩ := he
  choose c hc using hg
  exact same_product h g x hx c hc

theorem specialize {u v : Vec (deg L)} (x : ℂ → Fin (deg L) → Vec 2)
    (φ : Module.Dual ℂ (Form L)) (hn : ∀ t, φ (Terminal.product (two L) (x t)) = 1)
    (hx : ∀ i j, ∃ a b : ℂ, ∀ t, x t i j = a + t * b)
    (hu : ∀ t, t ≠ 0 → Projective u (x t)) (hv : Projective v (x 0)) :
    algebra h v ≤ algebra h u := by
  let y := fun t : Unit → ℂ ↦ x (t ())
  have hp (i j) : PolyOn id (fun t ↦ y t i j) := by
    obtain ⟨a,b,hab⟩ := hx i j
    exact ((PolyOn.const _ a).add ((PolyOn.coord id ()).mul (.const _ b))).congr
      fun t ↦ (hab (t ())).symm
  rw [hv.same h (Shape.nonzero_of_value (hn 0))]
  exact h.line_family (w := fun t ↦ Terminal.product (two L) (y t))
    (fun t ↦ hn (t ())) (polynomial_factors (H := two L) (y := y) hp)
    (PolyOn.coord id ()) ⟨fun _ ↦ 1,one_ne_zero⟩
    (fun t ht ↦ ((hu _ ht).same h _).symm) (fun _ ↦ 0)

/-- Collapse every point to the same affine point. -/
theorem contract {u v : Vec (deg L)} (hv : Constant v) :
    algebra h v ≤ algebra h u := by
  let x := fun t : ℂ ↦ fun i ↦ tip (t * u i)
  apply specialize h x (coefficient L (deg L))
    (fun t ↦ affine_monic (L := L) (fun i ↦ t * u i))
  · intro i j
    fin_cases j
    · exact ⟨1,0,by simp [x]⟩
    exact ⟨0,u i,by simp [x]⟩
  · intro t ht
    refine ⟨frame ![1,0] ![0,t] (by simp [ht]),fun i ↦ ⟨1,?_⟩⟩
    ext j
    fin_cases j <;> simp [x,frame_apply,mul_comm]
  let j : Fin (deg L) := ⟨0,by simp [deg,two,lastDegree]⟩
  refine ⟨frame ![1,-v j] ![0,1] (by simp),fun i ↦ ⟨1,?_⟩⟩
  ext k
  fin_cases k <;> simp [x,frame_apply,hv i j]

end FiniteHilbert.BinaryForms
