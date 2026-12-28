import FiniteHilbert.EightLift

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

/-! Eliminate the repeated factor. Modulo the derivative, every polynomial
test at the marked root has a representative U + Vt. Two elementary
resultants suffice, including at a triple root. -/

def L (E : Coeff) := 9*E.r+E.p*E.q
def R (E : Coeff) := 6*E.q+2*E.p^2
def norm (E : Coeff) (u v : ℂ) := E.q*v^2-2*E.p*u*v-3*u^2

theorem linear_root {E : Coeff} {t : ℂ} (h : Marked (center E t)) :
    L E + R E*t = 0 := by
  obtain ⟨hq,hr⟩ := h
  simp only [center] at hq hr
  unfold L R
  linear_combination 9*hr+(E.p-3*t)*hq

theorem root_equations {E : Coeff} {t u v : ℂ} (h : Marked (center E t))
    (hu : u+v*t = 0) : norm E u v = 0 ∧ R E*u-L E*v = 0 := by
  constructor
  · have ht := h.1
    simp only [center] at ht
    unfold norm
    linear_combination v^2*ht-(2*E.p*v+3*u-3*v*t)*hu
  linear_combination R E*hu-v*linear_root h

variable {m : ℕ} {β γ : Law m} {S : Law m → Coeff}
  {f g : Law m → ℂ → ℂ} {u v : Law m → ℂ}

theorem PolyCoeff.L (h : PolyCoeff S) : PolyOn lawCoordinates (fun z ↦ L (S z)) :=
  ((PolyOn.const _ 9).mul h.r).add (h.p.mul h.q)

theorem PolyCoeff.R (h : PolyCoeff S) : PolyOn lawCoordinates (fun z ↦ R (S z)) :=
  ((PolyOn.const _ 6).mul h.q).add ((PolyOn.const _ 2).mul (h.p.pow 2))

theorem PolyCoeff.norm (h : PolyCoeff S) (hu : PolyOn lawCoordinates u) (hv : PolyOn lawCoordinates v) :
    PolyOn lawCoordinates (fun z ↦ norm (S z) (u z) (v z)) :=
  ((h.q.mul (hv.pow 2)).sub ((((PolyOn.const _ 2).mul h.p).mul hu).mul hv)).sub
    ((PolyOn.const _ 3).mul (hu.pow 2))

def Expr (S : Law m → Coeff) (f : Law m → ℂ → ℂ) : Prop :=
  ∃ u v : Law m → ℂ, PolyOn lawCoordinates u ∧ PolyOn lawCoordinates v ∧
    ∀ z t, Marked (center (S z) t) → f z t = u z + v z*t

namespace Expr

theorem base (S : Law m → Coeff) (hu : PolyOn lawCoordinates u) : Expr S (fun z _ ↦ u z) :=
  ⟨u,fun _ ↦ 0,hu,PolyOn.const _ _,fun _ _ _ ↦ by simp⟩

theorem const (S : Law m → Coeff) (r : ℂ) : Expr S (fun _ _ ↦ r) := base S (PolyOn.const _ r)

theorem root (S : Law m → Coeff) : Expr S (fun _ t ↦ t) :=
  ⟨fun _ ↦ 0,fun _ ↦ 1,PolyOn.const _ _,PolyOn.const _ _,fun _ _ _ ↦ by simp⟩

theorem add (hf : Expr S f) (hg : Expr S g) : Expr S (fun z t ↦ f z t+g z t) := by
  obtain ⟨u,v,hu,hv,he⟩ := hf
  obtain ⟨a,b,ha,hb,ha'⟩ := hg
  refine ⟨_,_,hu.add ha,hv.add hb,fun z t ht ↦ ?_⟩
  simp only [he z t ht,ha' z t ht]
  ring

theorem sub (hf : Expr S f) (hg : Expr S g) : Expr S (fun z t ↦ f z t-g z t) := by
  obtain ⟨u,v,hu,hv,he⟩ := hf
  obtain ⟨a,b,ha,hb,ha'⟩ := hg
  refine ⟨_,_,hu.sub ha,hv.sub hb,fun z t ht ↦ ?_⟩
  simp only [he z t ht,ha' z t ht]
  ring

theorem mul (hf : Expr S f) (hg : Expr S g) (hp : PolyCoeff S) :
    Expr S (fun z t ↦ f z t*g z t) := by
  obtain ⟨u,v,hu,hv,he⟩ := hf
  obtain ⟨a,b,ha,hb,ha'⟩ := hg
  have hw := (hv.mul hb).mul (PolyOn.const _ (1/3))
  refine ⟨_,_,(hu.mul ha).add (hw.mul hp.q),
    ((hu.mul hb).add (hv.mul ha)).add ((hw.mul (PolyOn.const _ 2)).mul hp.p),fun z t ht ↦ ?_⟩
  simp only [he z t ht,ha' z t ht]
  have hq := ht.1
  simp only [center] at hq
  linear_combination -v z*b z/3*hq

theorem square (hf : Expr S f) (hp : PolyCoeff S) : Expr S (fun z t ↦ f z t ^ 2) := by
  simp only [pow_two]
  exact hf.mul hf hp

theorem transfer (hf : Expr S f) (hs : PolyCoeff S) (h : Degenerates β γ)
    (hγ : Marked (S γ)) (hβ : ∀ z ∈ lawOrbit β, ∃ t, Marked (center (S z) t) ∧ f z t = 0) :
    f γ 0 = 0 := by
  obtain ⟨u,v,hu,hv,he⟩ := hf
  have hh (z) (hz : z ∈ lawOrbit β) : norm (S z) (u z) (v z) = 0 ∧
      R (S z)*u z-L (S z)*v z = 0 := by
    obtain ⟨t,ht,hf⟩ := hβ z hz
    exact root_equations ht ((he z t ht).symm.trans hf)
  have h1 := h.zero (hs.norm hu hv) (fun z hz ↦ (hh z hz).1)
  have h2 := h.zero ((hs.R.mul hu).sub (hs.L.mul hv)) (fun z hz ↦ (hh z hz).2)
  rw [he _ _ (by simp [Marked,center,hγ.1,hγ.2]),mul_zero,add_zero]
  simp only [norm,L,R,hγ.1,hγ.2,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at h1 h2
  by_cases hp : (S γ).p = 0
  · simpa [hp] using h1
  simpa [hp] using h2

end Expr

namespace PolyCoeff

variable (h : PolyCoeff S)
include h

theorem cp : Expr S (fun z t ↦ (center (S z) t).p) :=
  (Expr.base S h.p).sub ((Expr.const S 3).mul (Expr.root S) h)

theorem ca : Expr S (fun z t ↦ (center (S z) t).a) :=
  ((Expr.base S h.a).add ((Expr.base S h.b).mul (Expr.root S) h)).add
    ((Expr.base S h.k).mul ((Expr.root S).square h) h)

theorem cb : Expr S (fun z t ↦ (center (S z) t).b) :=
  (Expr.base S h.b).add (((Expr.const S 2).mul (Expr.base S h.k) h).mul (Expr.root S) h)

theorem cc : Expr S (fun z t ↦ (center (S z) t).c) :=
  ((Expr.base S h.c).add ((Expr.base S h.d).mul (Expr.root S) h)).add
    ((Expr.base S h.j).mul ((Expr.root S).square h) h)

theorem cd : Expr S (fun z t ↦ (center (S z) t).d) :=
  (Expr.base S h.d).add (((Expr.const S 2).mul (Expr.base S h.j) h).mul (Expr.root S) h)

theorem delta : Expr S (fun z t ↦ (center (S z) t).b^2-4*(center (S z) t).p*(center (S z) t).c) :=
  (h.cb.square h).sub (((Expr.const S 4).mul h.cp h).mul h.cc h)

theorem tip : Expr S (fun z t ↦ (center (S z) t).k^2+3*(center (S z) t).d) :=
  ((Expr.base S h.k).square h).add ((Expr.const S 3).mul h.cd h)

theorem marked (hd : Degenerates β γ)
    (hs : ∀ z ∈ lawOrbit β, ∃ t, Marked (center (S z) t))
    (hr : (S γ).r = 0) (hq : (S γ).q = 0 ∨ (S γ).p^2+4*(S γ).q ≠ 0) :
    Marked (S γ) := by
  have hh := hd.zero (h.norm h.L h.R) (by
    intro z hz
    obtain ⟨t,ht⟩ := hs z hz
    exact (root_equations ht (linear_root ht)).1)
  refine ⟨hq.elim id fun hn ↦ ?_,hr⟩
  have he : 9*(S γ).q^2*((S γ).p^2+4*(S γ).q) = 0 := by
    unfold Eight.norm Eight.L Eight.R at hh
    rw [hr] at hh
    linear_combination hh
  simpa [hn] using he

end PolyCoeff

@[simp] theorem center_zero (D : Coeff) : center D 0 = D := by simp [center]

end FiniteHilbert.Eight
