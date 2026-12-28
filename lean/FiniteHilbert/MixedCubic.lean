import FiniteHilbert.MovingPlane

/-!
# Vanishing after two restrictions

Once a solution vanishes on V × W × W, the equation makes
C(Ax,y,Az) skew in x and y for x,y,z in W. It is also symmetric
in x and z. These two symmetries force it to vanish.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}
variable {W Z : Submodule ℂ V}

namespace Solution

variable (C : Solution A t)

theorem on_image_basis {ι : Type} (b : Basis ι ℂ U) {y z : V}
    (h : ∀ i, C.val (A (b i).val) y z = 0) {x : V} (hx : x ∈ U) :
    C.val (A x) y z = 0 := by
  have he : Submodule.span ℂ (Set.range (A ∘ U.subtype ∘ b)) = U.map A := by
    rw [Set.range_comp,Set.range_comp,← Submodule.map_span,← Submodule.map_span,
      b.span_eq,Submodule.map_top,Submodule.range_subtype]
  apply C.on_span (S := Set.range (A ∘ U.subtype ∘ b)) _ (he.symm ▸
    (show A x ∈ U.map A from ⟨x,hx,rfl⟩))
  rintro _ ⟨i,rfl⟩
  exact h i

theorem join {y z : V} (h : ∀ x ∈ U, C.val x y z = 0)
    (g : ∀ x ∈ Z, C.val x y z = 0) {x : V} (hx : x ∈ U ⊔ Z) :
    C.val x y z = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [C.add,h _ hu,g _ hv,zero_add]

theorem rise (e : Splitting A U W Z) {y z : V} (h : ∀ x ∈ W, C.val x y z = 0)
    (g : ∀ x ∈ W, C.val (A x) y z = 0) (x : V) : C.val x y z = 0 := by
  apply C.join h (Z := U.map A) _ (e.whole.symm ▸ (show x ∈ (⊤ : Submodule ℂ V) from trivial))
  rintro _ ⟨u,hu,rfl⟩
  exact g u (e.middle ▸ (show u ∈ U ⊔ Z from (show U ≤ U ⊔ Z from le_sup_left) hu))

theorem skew (h : ∀ x, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (z : V) :
    C.val (A x) y z + C.val (A y) x z = 0 := by
  have he := C.equation x y z
  rw [C.first x (A y),C.reverse x y (A z),h _ _ hy _ hx,
    C.reverse x y z,h _ _ hy _ hx,mul_zero,add_zero] at he
  exact he

theorem twice (h : ∀ x, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0)
    {x y z : V} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    C.val (A x) y (A z) = 0 := by
  have h₁ := C.skew h hx hy (A z)
  have h₂ := C.skew h hz hx (A y)
  have h₃ := C.skew h hy hz (A x)
  rw [C.reverse (A y) x] at h₁
  rw [C.reverse (A x) z] at h₂
  rw [C.reverse (A z) y] at h₃
  linear_combination (h₁ - h₂ + h₃) / 2


theorem diagonal (e : Splitting A U W Z)
    (h : ∀ x, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0) (v : V) : C.val v v v = 0 := by
  have h₂ (x : V) (y : V) (hy : y ∈ W) (z : V) : C.val x y z = 0 := by
    apply C.rise e _ _ x
    · intro u hu
      rw [C.reverse,h _ _ hy _ hu]
    intro u hu
    rw [C.reverse]
    apply C.rise e _ _ z
    · intro w hw
      rw [C.reverse,h _ _ hy _ hw]
    exact fun _ hw ↦ C.twice h hw hy hu
  apply C.rise e _ _ v
  · intro u hu
    rw [C.first,h₂ _ _ hu]
  intro u hu
  have ht (y z : V) : C.val u y z = 0 := by rw [C.first,h₂ _ _ hu]
  have he := C.equation u v v
  rw [ht,ht,ht,mul_zero,add_zero,add_zero] at he
  exact he

end Solution

end FiniteHilbert.Terminal.Cubic
