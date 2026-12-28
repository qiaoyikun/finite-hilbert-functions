import FiniteHilbert.UniquePole

/-! A reduction test for trivial projective symmetry. Three fixed
points suffice. Only division-free cross ratios are reduced, so no
choice of a representative projectivity is needed. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {k L : Subfield ℂ}
open Complex
variable {R S : Type*} [Ring R] [Ring S]

def UniqueFrame (x : Fin d → S) (i j l : Fin d) : Prop :=
  ∀ a b c : Fin d, Triple a b c →
    (∀ m, ∃ n, Cross (x i) (x j) (x l) (x m) (x a) (x b) (x c) (x n)) →
    a = i ∧ b = j ∧ c = l

theorem reduce_cross {p q r t a b c z : R} {f : R →+* ℂ} (hf : Function.Injective f)
    (g : R →+* S)
    (h : Cross (f p) (f q) (f r) (f t) (f a) (f b) (f c) (f z)) :
    Cross (g p) (g q) (g r) (g t) (g a) (g b) (g c) (g z) := by
  have he : Cross p q r t a b c z := by
    unfold Cross
    apply hf
    simpa only [num,map_sub,map_mul] using h
  simpa only [Cross,num,map_sub,map_mul] using congrArg g he

theorem UniqueFrame.rigid {i j l : Fin d} {x : Fin d → R} {f : R →+* ℂ}
    (hf : Function.Injective f) (g : R →+* S)
    (ht : UniqueFrame (g ∘ x) i j l) (h : u ∈ images (f ∘ x))
    (hi : Function.Injective (g ∘ x)) (hne : Triple i j l) : TrivialSymmetry u := by
  have hx : Function.Injective x := Function.Injective.of_comp hi
  have hu : Function.Injective u := fun a b he ↦
    (hf.comp hx) ((images.blocks h a b).mpr he)
  intro π hπ
  have hn : Triple (π i) (π j) (π l) :=
    ⟨π.injective.ne hne.1,π.injective.ne hne.2.1,π.injective.ne hne.2.2⟩
  have ha : (f ∘ x) ∘ π ∈ images (f ∘ x) := by
    obtain ⟨G,hG⟩ := images.inverse h
    exact images.trans (images.trans h hπ) ⟨G,fun a ↦ hG (π a)⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht _ _ _ hn (fun m ↦ ⟨π m,reduce_cross hf g
    (cross_of_images ha i j l m)⟩)
  exact (images.fixed hπ (i := i) (j := j) (k := l)
    ⟨hu.ne hne.1,hu.ne hne.2.1,hu.ne hne.2.2⟩
    (congrArg u h₁) (congrArg u h₂) (congrArg u h₃)).symm

end FiniteHilbert.BinaryForms.Ordered
