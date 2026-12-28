import FiniteHilbert.MixedCubic

/-!
# Independent initial values on a moving plane

Use the equation on U × U × U once for each unordered triple.
The remaining initial values on AU × U × Z are alternating in the
two indices from U.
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

theorem min_zero {ι : Type} [LinearOrder ι] (f : ι → ι → ι → ℂ)
    (hs : ∀ i j k, f i j k = f i k j)
    (hc : ∀ i j k, f i j k + f j i k + f k i j = 0)
    (h : ∀ i j k, j < i → j ≤ k → f i j k = 0) (i j k : ι) :
    f i j k = 0 := by
  have hl (a b c : ι) (hba : b < a) : f a b c = 0 := by
    rcases le_total b c with hbc|hcb
    · exact h _ _ _ hba hbc
    rw [hs]
    exact h _ _ _ (lt_of_le_of_lt hcb hba) hcb
  rcases lt_trichotomy i j with hij|rfl|hji
  · rcases lt_trichotomy i k with hik|rfl|hki
    · simpa only [hl _ _ _ hij,hl _ _ _ hik,add_zero] using hc i j k
    · have he := hc i j i
      rw [hl _ _ _ hij,hs i i j] at he
      linear_combination he / 2
    rw [hs,hl _ _ _ hki]
  · rcases lt_trichotomy i k with hik|rfl|hki
    · have he := hc i i k
      rw [hl _ _ _ hik] at he
      linear_combination he / 2
    · linear_combination hc i i i / 3
    rw [hs,hl _ _ _ hki]
  exact hl _ _ _ hji

theorem off_diagonal {ι : Type} [LinearOrder ι] (f : ι → ι → ℂ)
    (hs : ∀ i j, f i j + f j i = 0)
    (h : ∀ i j, i < j → f i j = 0) (i j : ι) : f i j = 0 := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact h _ _ hij
  · linear_combination hs i i / 2
  simpa only [h _ _ hji,add_zero] using hs i j


theorem initial {ι κ : Type} [LinearOrder ι] (b : Basis ι ℂ U) (d : Basis κ ℂ Z)
    (e : Splitting A U W Z)
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0)
    (h₁ : ∀ i j k, j < i → j ≤ k → C.val (A (b i).val) (b j).val (b k).val = 0)
    (h₂ : ∀ i j k, i < j → C.val (A (b i).val) (b j).val (d k).val = 0) :
    ∀ u ∈ U, ∀ y ∈ U, ∀ z ∈ W, C.val (A u) y z = 0 := by
  have hu : U ≤ W := e.middle ▸ (show U ≤ U ⊔ Z from le_sup_left)
  have hz : Z ≤ W := e.middle ▸ (show Z ≤ U ⊔ Z from le_sup_right)
  let v := fun i ↦ (b i).val
  have hw (i : ι) := hu (b i).property
  have h3 (i j : ι) {z : V} (hzw : z ∈ W) :
      C.val (A (v i)) (v j) z + C.val (A (v j)) (v i) z +
        C.val (A z) (v i) (v j) = 0 := by
    have he := C.equation (v i) (v j) z
    rw [C.first (v i) (A (v j)),← C.cycle (A z),h _ (hw i) _ (hw j) _ hzw,mul_zero] at he
    exact he
  intro u hU y hy z hwz
  apply C.on_image_basis b _ hU
  intro i
  rw [C.cycle]
  apply C.on_basis b _ hy
  intro j
  rw [C.cycle]
  apply C.join (U := U) (Z := Z) _ _ (e.middle.symm ▸ hwz)
  · intro x hx
    apply C.on_basis b _ hx
    intro k
    rw [C.cycle]
    exact min_zero (fun i j k ↦ C.val (A (v i)) (v j) (v k))
      (fun _ _ _ ↦ C.last _ _ _) (fun i j k ↦ h3 i j (hw k)) h₁ i j k
  intro x hx
  apply C.on_basis d _ hx
  intro k
  rw [C.cycle]
  apply off_diagonal (fun i j ↦ C.val (A (v i)) (v j) (d k).val) _
    (fun i j hij ↦ h₂ i j k hij) i j
  intro i j
  simpa only [h (A (d k).val) (e.landing (d k).property) (v i) (hw i) (v j) (hw j),add_zero] using
    h3 i j (hz (d k).property)


theorem from_initial (e : Splitting A U W Z)
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.val x y z = 0)
    (f : ∀ u ∈ U, ∀ y ∈ U, ∀ z ∈ W, C.val (A u) y z = 0) :
    ∀ v, C.val v v v = 0 := by
  have hu : U ≤ W := e.middle ▸ (show U ≤ U ⊔ Z from le_sup_left)
  have hz : Z ≤ W := e.middle ▸ (show Z ≤ U ⊔ Z from le_sup_right)
  apply C.diagonal e
  intro x y hy z hwz
  apply C.join (U := W) (fun a ha ↦ h a ha y hy z hwz) (Z := U.map A) _
    (e.whole.symm ▸ (show x ∈ (⊤ : Submodule ℂ V) from trivial))
  rintro _ ⟨u,hU,rfl⟩
  rw [C.cycle]
  apply C.join (U := U) (Z := Z) _ _ (e.middle.symm ▸ hy)
  · intro v hv
    rw [← C.cycle]
    exact f u hU v hv z hwz
  intro v hv
  rw [C.cycle]
  apply C.join (U := U) (Z := Z) _ _ (e.middle.symm ▸ hwz)
  · intro w hw
    rw [C.first]
    exact f u hU w hw v (hz hv)
  intro w hw
  rw [C.cycle]
  have he := C.equation u v w
  have av : A v ∈ W := e.landing hv
  have aw : A w ∈ W := e.landing hw
  rw [h _ (hu hU) _ av _ (hz hw),h _ (hu hU) _ (hz hv) _ aw,
    h _ (hu hU) _ (hz hv) _ (hz hw),mul_zero,add_zero,add_zero] at he
  exact he

end Solution

end FiniteHilbert.Terminal.Cubic
