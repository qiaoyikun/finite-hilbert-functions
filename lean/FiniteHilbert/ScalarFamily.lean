import FiniteHilbert.ScalarModels
import HilbertModality.CubicFinite
import HilbertModality.QuarticFinite

/-! Realization and polynomial arcs for the two binary scalar tails. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module Filter
namespace FiniteHilbert.ScalarTail

variable {e d : ℕ} {A : LocalModel} {H : HF} {a b c : ℂ} {f g : Coeff}

def Form (A : LocalModel) (e d : ℕ) (f : Coeff) := ∃ x y, Presented A x y e d f

theorem Form.scale (w : Form A e d f) (hd : d < e)
    {t u : ℂ} (ht : t ≠ 0) (hu : u ≠ 0)
    (h : ∀ q, 0 < q → q ≤ d → t^q*f q = u*g q) : Form A e d g := by
  obtain ⟨x,y,w⟩ := w
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < e-d)
  have hr0 : r ≠ 0 := fun he ↦ hu (by rw [← hr,he,zero_pow (by omega)])
  let φ := algebraMap ℂ A.carrier
  have hv := (isUnit_iff_ne_zero.mpr hr0).map φ
  refine ⟨_,_,((w.gen.swap.scale hv).swap.scale
    ((isUnit_iff_ne_zero.mpr (mul_ne_zero hr0 ht)).map φ)),w.nil,?_⟩
  intro p q hq hp
  have hh : r^p*(r*t)^q*f q = g q*r^e := by
    rw [mul_pow,← mul_assoc,← pow_add,hp,mul_assoc,h q hq (by omega),← hr]
    calc
      _ = g q*(r^d*r^(e-d)) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hd.le]
  simp only [φ,mul_pow,mul_mul_mul_comm _ (x^p),w.top p q hq hp,Algebra.smul_def,
    ← map_pow,← mul_assoc,← map_mul]
  rw [← hh,mul_pow r t,← mul_assoc]

def cubic (a b c : ℂ) : Coeff := fun q ↦ if q = 1 then a else if q = 2 then b else c
def quartic (a b c : ℂ) : Coeff := fun q ↦ if q = 1 then 0 else cubic a b c (q-1)

theorem cubic_iff (hn : maximal A^(e+1) = ⊥) :
    Form A e 3 (cubic a b c) ↔ ∃ x y, Gen A x y ∧
      x^2*y = a • x^e ∧ x*y^2 = b • x^e ∧ y^3 = c • x^e := by
  constructor
  · rintro ⟨x,y,w⟩
    exact ⟨x,y,w.gen,by simpa using w.top 2 1 (by decide) rfl,
      by simpa using w.top 1 2 (by decide) rfl,by simpa using w.top 0 3 (by decide) rfl⟩
  rintro ⟨x,y,h,h1,h2,h3⟩
  refine ⟨x,y,h,hn,?_⟩
  intro p q hq hp
  rcases (by omega : p = 2 ∧ q = 1 ∨ p = 1 ∧ q = 2 ∨ p = 0 ∧ q = 3) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cubic,h1,h2,h3]

theorem quartic_iff (hn : maximal A^(e+1) = ⊥) :
    Form A e 4 (quartic a b c) ↔ Quartic.Form A e a b c := by
  constructor
  · rintro ⟨x,y,w⟩
    refine ⟨x,y,w.gen,?_,?_,?_,?_⟩
    · simpa [quartic] using w.top 3 1 (by decide) rfl
    · simpa [quartic,cubic,Algebra.smul_def] using w.top 2 2 (by decide) rfl
    · simpa [quartic,cubic,Algebra.smul_def] using w.top 1 3 (by decide) rfl
    · simpa [quartic,cubic,Algebra.smul_def] using w.top 0 4 (by decide) rfl
  rintro ⟨x,y,h,h0,h1,h2,h3⟩
  refine ⟨x,y,h,hn,?_⟩
  intro p q hq hp
  rcases (by omega : p = 3 ∧ q = 1 ∨ p = 2 ∧ q = 2 ∨ p = 1 ∧ q = 3 ∨ p = 0 ∧ q = 4)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [quartic,cubic,h0,h1,h2,h3,Algebra.smul_def]

structure Family (H : HF) (e d : ℕ) : Prop where
  start : 2 ≤ d
  bound : d ≤ e
  last : lastDegree H = e
  card : e + Fintype.card (Mixed d) = radicalDim H
  exists_model : Realizable H
  normal : ∀ {A}, HasHilbert A H → ∃ a b c, Form A e d
    (if d = 3 then cubic a b c else quartic a b c)

theorem family3 (s : ℕ) : Family (Cubic.F s) (s+3) 3 := by
  refine ⟨by decide,by omega,Cubic.deg _,?_,?_,?_⟩
  · rw [show Fintype.card (Mixed 3) = 3 by decide]
    simp [radicalDim,Cubic.F,block,List.sum_replicate]
    omega
  · have h : f5 (Cubic.F s) = true := by
      simp [f5,Cubic.F,block,List.replicate_succ]
    exact (admissible_templates (.inl (by simp [FiniteTemplate,finiteTests,h]))).realizable
  intro A ha
  obtain ⟨x,y,i,j,k,h,h1,h2,h3⟩ := Cubic.normal ha
  have hn := ha.2.2.1
  rw [Cubic.deg] at hn
  exact ⟨_,_,_,(cubic_iff hn).mpr ⟨x,y,h,h1,h2,h3⟩⟩

theorem family4 (s : ℕ) : Family (Quartic.F s) (s+5) 4 := by
  refine ⟨by decide,by omega,Quartic.deg _,?_,?_,?_⟩
  · rw [show Fintype.card (Mixed 4) = 6 by decide]
    simp [radicalDim,Quartic.F,block,List.sum_replicate]
    omega
  · have h : f6 (Quartic.F s) = true := by
      simp [f6,Quartic.F,block,List.replicate_succ]
    exact (admissible_templates (.inl (by simp [FiniteTemplate,finiteTests,h]))).realizable
  intro A ha
  obtain ⟨i,j,k,h⟩ := Quartic.normal ha
  have hn := ha.2.2.1
  rw [Quartic.deg] at hn
  exact ⟨_,_,_,(quartic_iff hn).mpr h⟩

namespace Family
variable (h : Family H e d) (B : Frame e d (radicalDim H))
include h

theorem frame : Nonempty (Frame e d (radicalDim H)) := by
  have he : Fintype.card (Idx e d) = Fintype.card (Fin (radicalDim H)) := by
    simp only [Idx,Fintype.card_sum,Fintype.card_fin,h.card]
  exact ⟨(Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq he).symm⟩

theorem mem (f : Coeff) : law B f ∈ X H := by
  obtain ⟨A,ha⟩ := h.exists_model
  obtain ⟨_,_,_,_,_,w⟩ := h.normal ha
  exact mem_of_one B h.start h.bound (ModelsLaw.mem_X (w.models B ha h.start h.bound) ha) f

theorem curve {l : ℂ → Coeff} (hp : ∀ q, ScalarCurve (fun t ↦ l t q))
    (ho : ∀ᶠ t in cofinite, ∀ {A}, HasHilbert A H → Form A e d (l t) → Form A e d f) :
    Degenerates (law B f) (law B (l 0)) := by
  refine closure_of_curve (poly B hp) ?_ 0
  filter_upwards [ho] with t ht
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ (h.mem B (l t))
  have hn := ha.2.2.1
  rw [h.last] at hn
  obtain ⟨x,y,w⟩ := ht ha (of_models B h.start h.bound hn hm)
  exact (isomorphic_iff_lawOrbit (w.models B ha h.start h.bound) hm).mp ⟨AlgEquiv.refl⟩

end Family

theorem Form.nil {A e d f} (w : Form A e d f) : maximal A^(e+1) = ⊥ := by
  obtain ⟨_,_,w⟩ := w
  exact w.nil

theorem poly_cubic {a b c : ℂ → ℂ} (ha : ScalarCurve a) (hb : ScalarCurve b)
    (hc : ScalarCurve c) (q : ℕ) : ScalarCurve (fun t ↦ cubic (a t) (b t) (c t) q) := by
  by_cases h : q = 1
  · simpa only [cubic,if_pos h]
  by_cases h' : q = 2
  · simpa only [cubic,if_neg h,if_pos h']
  simpa only [cubic,if_neg h,if_neg h']

end FiniteHilbert.ScalarTail
