import FiniteHilbert.TenCompare
import FiniteHilbert.StringCurves

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

open Fixed FiniteHilbert.Ternary

variable {p k m n : ℕ}


structure PolyData (M : ℂ → Data) : Prop where
  fixed : ∀ t, (M t).p = (M 0).p
  a : ScalarCurve (fun t ↦ (M t).a)
  b : ScalarCurve (fun t ↦ (M t).b)
  c : ScalarCurve (fun t ↦ (M t).c)
  d : ScalarCurve (fun t ↦ (M t).d)
  l : ScalarCurve (fun t ↦ (M t).l)
  m : ScalarCurve (fun t ↦ (M t).m)

theorem poly (B : Frame k m) {M : ℂ → Data} (h : PolyData M) :
    PolynomialCurve (fun t ↦ law B (M t)) := by
  have hN : VecCurve (fun t ↦ T B (M t).N) :=
    (VecCurve.smul h.d (VecCurve.const _)).add (VecCurve.smul h.c (VecCurve.const _))
  have hM : VecCurve (fun t ↦ T B (M t).M) :=
    (VecCurve.smul h.m (VecCurve.const _)).add (VecCurve.smul h.l (VecCurve.const _))
  apply curve_on_basis B
  rintro ((i|i)|i) ((j|j)|j) <;> simp only [on_basis,entry] <;> try exact VecCurve.const _
  · simp only [square,h.fixed]
    exact (VecCurve.smul h.a (VecCurve.const _)).add (VecCurve.smul h.b (VecCurve.const _))
  · by_cases hi : i.val = 0
    · simp only [if_pos hi];exact hN
    simp only [if_neg hi];exact VecCurve.const _
  · by_cases hj : j.val = 0
    · simp only [if_pos hj];exact hN
    simp only [if_neg hj];exact VecCurve.const _
  exact hM

def Generic (t : ℂ) := t ≠ 0 ∧ t + 2 ≠ 0 ∧ t ≠ 1

def Family (k : ℕ) (D E : Data) :=
  ∃ M : ℂ → Data, PolyData M ∧ M 0 = E ∧
    ∀ t, Generic t → Valid k (M t) ∧ Same k D (M t)

open Filter

theorem curve (B : FrameAt n) (hn : (n+2)%3 ≠ 1) {D : Data} (hD : Valid (n+3) D)
    (M : ℂ → Data) (hp : PolyData M)
    (hh : ∀ t, Generic t → Valid (n+3) (M t) ∧ Same (n+3) D (M t)) :
    Degenerates (law B D) (law B (M 0)) := by
  apply closure_of_curve (poly B hp) _ 0
  rw [eventually_cofinite]
  apply (show ({0,-2,1} : Set ℂ).Finite by simp).subset
  intro t ht
  by_contra he
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at he
  have hs := hh t ⟨he.1,fun h ↦ he.2.1 (by linear_combination h),he.2.2⟩
  exact ht ((orbit_iff B hn hD hs.1).mpr hs.2)

theorem arc (B : FrameAt n) (hn : (n+2)%3 ≠ 1) {D E : Data}
    (hD : Valid (n+3) D) (h : Family (n+3) D E) :
    Degenerates (law B D) (law B E) := by
  obtain ⟨M,hp,rfl,hh⟩ := h
  exact curve B hn hD M hp hh

open ScalarCurve

def rising (p : ℕ) (i : Fin 6) (t : ℂ) :=
  row p (if p = 2 then t^2 else t) 1 (if p = 2 then t else 0) i

theorem poly_rising (p : ℕ) (i : Fin 6) : PolyData (rising p i) := by
  have ha : ScalarCurve (fun t ↦ if p = 2 then t^2 else t) := by
    split_ifs <;> first | exact param.pow 2 | exact param
  have hu : ScalarCurve (fun t ↦ if p = 2 then t else 0) := by
    split_ifs <;> first | exact param | exact const _
  fin_cases i <;> constructor <;> first | intro t;rfl | exact ha | exact hu | exact const _

theorem zero_rising (B : Frame k m) (hp : 2 ≤ p) (i : Fin 6) :
    law B (rising p i 0) = law B (ordinary (p+1) i) := by
  have hz : rising p i 0 = row p 0 1 0 i := by simp [rising]
  have he : headRoot (p+1) = 0 := if_neg (by omega)
  rw [hz,ordinary,he]
  have hs (j) : square B (row p 0 1 0 i) j = square B (row (p+1) 1 0 0 i) j := by
    fin_cases i <;> simp [row,square,Nat.add_assoc]
  have h₁ : (row p 0 1 0 i).N = (row (p+1) 1 0 0 i).N := by fin_cases i <;> rfl
  have h₂ : (row p 0 1 0 i).M = (row (p+1) 1 0 0 i).M := by fin_cases i <;> rfl
  refine B.ext fun a ↦ B.ext fun b ↦ ?_
  rcases a with (a|a)|a <;> rcases b with (b|b)|b <;> simp only [on_basis,entry,hs,h₁,h₂]

theorem vertical (B : FrameAt n) (hn : (n+2)%3 ≠ 1) (hp : 2 ≤ p) (hu : p < n+3)
    (i : Fin 6) : Degenerates (law B (ordinary p i)) (law B (ordinary (p+1) i)) := by
  rw [← zero_rising B hp]
  apply curve B hn (ordinary_valid hp hu.le _) _ (poly_rising p i)
  intro t ht
  have hk : 3 ≤ n+3 := by omega
  have ha : (if p = 2 then t^2 else t) ≠ 0 := by split <;> simp [ht.1]
  have hh : (if p = 2 then t else (0:ℂ))^2 =
      if p = 2 then (if p = 2 then t^2 else t) else 0 := by split_ifs <;> simp
  simp only [Valid,Same,rising,row_p,row_a,ordinary_p,flags_ordinary hk,flags_row hk _ _ _ ha hh]
  exact ⟨⟨hp,hu.le,fun _ ↦ ha⟩,trivial,trivial⟩

end FiniteHilbert.Ten
