import FiniteHilbert.NineCompare
import FiniteHilbert.StringCurves

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

structure PolyData (M : ℂ → Data) : Prop where
  a : ScalarCurve (fun t ↦ (M t).a)
  b : ScalarCurve (fun t ↦ (M t).b)
  c : ScalarCurve (fun t ↦ (M t).c)
  d : ScalarCurve (fun t ↦ (M t).d)
  l : ScalarCurve (fun t ↦ (M t).l)
  f : ScalarCurve (fun t ↦ (M t).f)
  g : ScalarCurve (fun t ↦ (M t).g)
  j : ScalarCurve (fun t ↦ (M t).j)
  p : ScalarCurve (fun t ↦ (M t).p)

variable {e m : ℕ} (B : BasisAt e m) {M : ℂ → Data}

theorem poly_mixed (h : PolyData M) (i : ℕ) (s : Side) :
    VecCurve (fun t ↦ mixed B (M t) i s) := by
  by_cases hi : i = 1
  · simp only [mixed,if_pos hi]
    cases s
    · exact VecCurve.smul h.a (VecCurve.const _)
    · exact VecCurve.smul h.b (VecCurve.const _)
    exact VecCurve.const ((0 : ℂ) • W B)
  simp only [mixed,if_neg hi]
  exact VecCurve.const _

theorem poly (h : PolyData M) : PolynomialCurve (fun t ↦ law B (M t)) := by
  apply curve_on_basis B
  rintro (i|i) (j|j) <;> simp only [law_basis,entry]
  · exact VecCurve.const _
  · exact poly_mixed B h _ _
  · exact poly_mixed B h _ _
  have a := VecCurve.const (W B)
  have b := VecCurve.const (X B)
  cases i <;> cases j
  · exact ((VecCurve.smul h.c a).add (VecCurve.smul (h.a.mul h.p) (VecCurve.const _))).add
      (VecCurve.smul h.f b)
  · exact (VecCurve.smul h.d a).add (VecCurve.smul h.g b)
  · exact VecCurve.smul h.p b
  · exact (VecCurve.smul h.d a).add (VecCurve.smul h.g b)
  · exact (VecCurve.smul h.l a).add (VecCurve.smul h.j b)
  · exact VecCurve.const _
  · exact VecCurve.smul h.p b
  · exact VecCurve.const _
  exact VecCurve.const _

def Fits (e : ℕ) (i : Fin 18) (D : Data) := Valid D ∧ flags e D = flags e (rep e i)

theorem fits_rep (e : ℕ) (i : Fin 18) : Fits e i (rep e i) := ⟨valid_rep _ _,rfl⟩

def Family (e : ℕ) (i j : Fin 18) :=
  ∃ M : ℂ → Data, PolyData M ∧ Fits e j (M 0) ∧ ∀ t : ℂ, t ≠ 0 → 1+t ≠ 0 → Fits e i (M t)

theorem family {i j : Fin 18} (M : ℂ → Data) (hp : PolyData M) (h : M 0 = rep e j)
    (hf : ∀ t : ℂ, t ≠ 0 → 1+t ≠ 0 → Fits e i (M t)) : Family e i j :=
  ⟨M,hp,h.symm ▸ fits_rep _ _,hf⟩

open Filter

theorem arc {s : ℕ} (B : FrameAt s) {i j : Fin 18} (h : Family (s+3) i j) :
    Degenerates (table B i) (table B j) := by
  obtain ⟨M,hp,⟨hj,ej⟩,hh⟩ := h
  have ha : Degenerates (table B i) (law B (M 0)) := by
    apply closure_of_curve (poly B hp) _ 0
    rw [eventually_cofinite]
    apply (show ({0,-1} : Set ℂ).Finite by simp).subset
    intro t ht
    by_contra hn
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hn
    have h1 : 1+t ≠ 0 := fun e ↦ hn.2 (by linear_combination e)
    have hx := hh t hn.1 h1
    exact ht (orbit_of_flags B hx.1 hx.2)
  exact ha.trans (.of_orbit (lawOrbit_symm (orbit_of_flags B hj ej)))

end FiniteHilbert.Nine
