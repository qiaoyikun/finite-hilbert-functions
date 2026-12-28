import FiniteHilbert.SevenFront
import FiniteHilbert.MovingDual

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

/- The two functionals measure leading coefficients modulo the fourth power
and residual coefficients along the last power, respectively. -/

structure Sample where
  a : ℂ
  b : ℂ
  c : ℂ
  v : ℂ
  w : ℂ

def measure (D : Data) : Sample := ⟨D.a,D.b,D.c,D.v,D.w⟩

def From (D : Data) (S : Sample) : Prop :=
  ∃ p q t r u v : ℂ,
    S.a = r*t*(p^2*D.a+2*p*q*D.b+q^2*D.c) ∧
    S.b = r*t^2*(p*D.b+q*D.c) ∧ S.c = r*t^3*D.c ∧
    (D.d = 0 → S.v = t^2*(p*(u*D.b+v*D.v)+q*(u*D.c+v*D.w)) ∧
      S.w = t^3*(u*D.c+v*D.w))

variable {e m : ℕ} (B : BasisAt e m) (D : Data)

def probe (β : Law m) (x y : Vec m) (f g : Dual ℂ (Vec m)) : Sample :=
  ⟨f (tri β y x x),f (tri β y y x),f (tri β y y y),g (tri β y y x),g (tri β y y y)⟩

theorem leading_values (he : 5 ≤ e) (f : Dual ℂ (Vec m))
    (hf : ∀ v ∈ powerFromOne (law B D) 3, f v = 0)
    {x y : Vec m} {p q t : ℂ} (hx : front B x = p • P B 1 + q • Y B)
    (hy : front B y = t • Y B) :
    f (tri (law B D) y x x) = f (R B)*t*(p^2*D.a+2*p*q*D.b+q^2*D.c) ∧
    f (tri (law B D) y y x) = f (R B)*t^2*(p*D.b+q*D.c) ∧
    f (tri (law B D) y y y) = f (R B)*t^3*D.c := by
  have h (u v w) := tri_front B D f he (leading B D f he hf) (all_K B u) (all_K B v) (all_K B w)
  have hX : f (X B) = 0 := hf _ (by rw [X,← W_pure B D];exact reach _ _ he (by omega))
  have hP : f (P B (e-1)) = 0 := hf _ (by rw [← W_pure B D];exact reach _ _ he (by omega))
  rw [h y x x,h y y x,
    h y y y,hx,hy]
  have h1 := yxx B D he
  have h2 := yyx B D he
  have h3 := yxy B D he
  have h4 := yyy B D he
  unfold tri at h1 h2 h3 h4 ⊢
  simp only [map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,h1,h3,h2,h4,
    hP,hX,smul_eq_mul]
  constructor
  · ring
  constructor <;> ring

theorem residual_values (he : 5 ≤ e) (hd : D.d = 0) (g : Dual ℂ (Vec m))
    {x y : Vec m} {p q t : ℂ} (hk : y ∈ K B 3)
    (hx : front B x = p • P B 1 + q • Y B) (hy : front B y = t • Y B) :
    g (tri (law B D) y y x) =
      t^2*(p*(g (R B)*D.b+g (X B)*D.v)+q*(g (R B)*D.c+g (X B)*D.w)) ∧
    g (tri (law B D) y y y) = t^3*(g (R B)*D.c+g (X B)*D.w) := by
  have h w := tri_front B D g he (residual B D g he hd) hk hk (all_K B w)
  rw [h x,h y,hx,hy]
  have h2 := yyx B D he
  have h4 := yyy B D he
  unfold tri at h2 h4 ⊢
  simp only [map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,h2,h4,hd,smul_eq_mul]
  constructor <;> ring

theorem probe_from (he : 5 ≤ e) (f g : Dual ℂ (Vec m))
    (hf : ∀ v ∈ powerFromOne (law B D) 3, f v = 0) (x y : Vec m)
    (hy : y ∈ K B 4) (hy' : D.d = 0 → y ∈ K B 3) :
    From D (probe (law B D) x y f g) := by
  obtain ⟨p,q,hx⟩ := decompose B x
  obtain ⟨t,ht⟩ := decompose_K B (by omega) hy
  obtain ⟨ha,hb,hc⟩ := leading_values B D he f hf hx ht
  exact ⟨p,q,t,f (R B),g (R B),g (X B),ha,hb,hc,fun hd ↦
    residual_values B D he hd g (hy' hd) hx ht⟩

def first := B.coord (.inr .r)
def last (he : 5 ≤ e) := B.coord (.inl ⟨e-1,by omega⟩)

theorem first_zero (he : 5 ≤ e) (hD : Valid D) :
    ∀ v ∈ powerFromOne (law B D) 3, first B v = 0 := by
  suffices powerFromOne (law B D) 3 ≤ LinearMap.ker (first B) from fun _ h ↦ this h
  rw [powers B D he hD,Words.layer,Submodule.span_le]
  rintro _ ⟨i|i,h,rfl⟩
  · simp [first,Basis.coord_apply]
  change 3 ≤ wt (e := e) (.inr i) at h
  cases i <;> simp [wt,size,xp,yp] at h

theorem probe_read (he : 5 ≤ e) :
    probe (law B D) (P B 1) (Y B) (first B) (last B he) = measure D := by
  have hn : (⟨e-1-1,by omega⟩ : Fin e) ≠ ⟨e-1,by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  rw [probe,yxx B D he,yyx B D he,yyy B D he]
  simp [first,last,R,X,P,measure,show 0 < e by omega,show 0 < e-1 by omega,
    Basis.coord_apply,Finsupp.single_apply,hn]

end FiniteHilbert.Seven
