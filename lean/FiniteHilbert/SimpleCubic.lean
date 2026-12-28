import FiniteHilbert.IndependentWeights
import FiniteHilbert.UnorderedCubic

/-!
# One cubic coefficient for a matrix of full transcendence degree
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Terminal.Flow FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Cubic

variable {n : ℕ} {T : Square n} {t : ℂ}

theorem supported (C : Solution (letters T) t)
    {x y z : Vec n} {a b c : ℂ} (hx : letters T x = a • x) (hy : letters T y = b • y)
    (hz : letters T z = c • z) (h : C.val x y z ≠ 0) : a+b+c = t := by
  have he := C.equation x y z
  rw [hx,hy,hz,C.smul,C.first x (b • y),C.smul,C.first y x,
    ← C.cycle (c • z),C.smul,C.cycle z x,← add_mul,← add_mul] at he
  exact mul_right_cancel₀ h he

theorem simple (hn : 0 < n) (ht : trSize ⊥ (Flow.entries T) = n^2) (t : ℂ) :
    Bounds (letters T) t 1 := by
  obtain ⟨b,d,hd,hb⟩ := generic_operator hn ht
  have hs (C : Solution (letters T) t) (i j l : Fin n)
      (he : C.val (b i) (b j) (b l) ≠ 0) : d i+d j+d l = t :=
    supported C (hb i) (hb j) (hb l) he
  have hu (C : Solution (letters T) t) (h : ∀ i j l, C.val (b i) (b j) (b l) = 0)
      (x : Vec n) : C.val x x x = 0 := by
    apply C.on_span (S := Set.range b) _ (by rw [b.span_eq]; trivial)
    rintro _ ⟨i,rfl⟩
    rw [C.cycle]
    apply C.on_span (S := Set.range b) _ (by rw [b.span_eq]; trivial)
    rintro _ ⟨j,rfl⟩
    rw [C.cycle]
    apply C.on_span (S := Set.range b) _ (by rw [b.span_eq]; trivial)
    rintro _ ⟨l,rfl⟩
    exact h l i j
  by_cases h : ∃ i j l, d i+d j+d l = t
  · obtain ⟨a,b',c,he⟩ := h
    refine ⟨{(b a,b b',b c)},Set.finite_singleton _,by simp,fun C hc ↦ hu C ?_⟩
    intro i j l
    by_contra hn
    have hw := triple_weight hd.linearIndependent ((hs C i j l hn).trans he.symm)
    have he' : ({b i,b j,b l} : Multiset (Vec n)) = {b a,b b',b c} := by
      simpa using congrArg (Multiset.map b) hw
    exact hn ((C.unordered he').trans (hc _ (Set.mem_singleton _)))
  refine ⟨∅,Set.finite_empty,by simp,fun C _ ↦ hu C ?_⟩
  intro i j l
  by_contra hn
  exact h ⟨i,j,l,hs C i j l hn⟩

end FiniteHilbert.Terminal.Cubic
