import HilbertModality.CubicFlex

/-!
# The equation dual to the action of a matrix on cubics

We use the symmetry identities of PlaneCubic.Sym. The carrier V
can be any complex vector space.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

structure Solution (A : Module.End ℂ V) (t : ℂ) where
  val : V → V → V → ℂ
  first (x y z) : val x y z = val y x z
  last (x y z) : val x y z = val x z y
  add (x y z w) : val (x+y) z w = val x z w + val y z w
  smul (c : ℂ) (x y z) : val (c • x) y z = c * val x y z
  equation (x y z) : val (A x) y z + val x (A y) z + val x y (A z) = t * val x y z

abbrev Triple (V : Type) := V × V × V

def Bounds (A : Module.End ℂ V) (t : ℂ) (m : ℕ) : Prop :=
  ∃ S : Set (Triple V), S.Finite ∧ S.ncard ≤ m ∧
    ∀ C : Solution A t, (∀ p ∈ S, C.val p.1 p.2.1 p.2.2 = 0) → ∀ v, C.val v v v = 0

namespace Solution

variable (C : Solution A t)

theorem cycle (x y z : V) : C.val x y z = C.val y z x :=
  (C.first _ _ _).trans (C.last _ _ _)

theorem reverse (x y z : V) : C.val x y z = C.val z y x :=
  (C.last _ _ _).trans (C.cycle _ _ _)

def read (y z : V) : Dual ℂ V where
  toFun x := C.val x y z
  map_add' x w := C.add x w y z
  map_smul' c x := C.smul c x y z

theorem on_span {S : Set V} {y z : V} (h : ∀ x ∈ S, C.val x y z = 0)
    {x : V} (hx : x ∈ Submodule.span ℂ S) : C.val x y z = 0 :=
  (show Submodule.span ℂ S ≤ LinearMap.ker (C.read y z) from
    Submodule.span_le.mpr (fun v hv ↦ h v hv)) hx

theorem on_basis {ι : Type} {W : Submodule ℂ V} (b : Basis ι ℂ W) {y z : V}
    (h : ∀ i, C.val (b i).val y z = 0) {x : V} (hx : x ∈ W) : C.val x y z = 0 := by
  have he : Submodule.span ℂ (Set.range (W.subtype ∘ b)) = W := by
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  rw [← he] at hx
  apply C.on_span _ hx
  rintro _ ⟨i,rfl⟩
  exact h i

end Solution

end FiniteHilbert.Terminal.Cubic
