import FiniteHilbert.NineTable

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

namespace Data

variable (D : Data)

/-- The determinants of Q and T, their mixed determinant, the binary
resultant, and the restriction of T to the kernel of (a,b). -/
def Δ := D.c*D.l-D.d^2
def δ := D.f*D.j-D.g^2
def mix := D.c*D.j-2*D.d*D.g+D.l*D.f
def res := D.mix^2 - 4*D.Δ*D.δ
def perp := D.a^2*D.j-2*D.a*D.b*D.g+D.b^2*D.f

def Aligned := D.Δ = 0 ∧ D.a*D.d = D.b*D.c ∧ D.a*D.l = D.b*D.d
def Tangent := D.Aligned ∧ D.mix = 0 ∧ D.perp = 0
def Proportional := D.c*D.g = D.d*D.f ∧ D.c*D.j = D.l*D.f ∧ D.d*D.j = D.l*D.g
def Null := D.c = 0 ∧ D.d = 0 ∧ D.l = 0
def Empty := D.Null ∧ D.f = 0 ∧ D.g = 0 ∧ D.j = 0

/-- Translation along the plane, triangular change of the two outputs,
and simultaneous congruence on the inputs. Only forward implications
are used, so none of these maps needs to be invertible. -/
def move (x y z : ℂ) : Data :=
  {D with a := x*D.a+y*D.c+z*D.d, b := x*D.b+y*D.d+z*D.l}

def output (l k h : ℂ) : Data :=
  ⟨l*D.a,l*D.b,l*D.c,l*D.d,l*D.l,k*D.c+h*D.f,k*D.d+h*D.g,k*D.l+h*D.j,0⟩

def pull (u v r s : ℂ) : Data :=
  ⟨u*D.a+v*D.b,r*D.a+s*D.b,
    u^2*D.c+2*u*v*D.d+v^2*D.l,u*r*D.c+(u*s+v*r)*D.d+v*s*D.l,r^2*D.c+2*r*s*D.d+s^2*D.l,
    u^2*D.f+2*u*v*D.g+v^2*D.j,u*r*D.f+(u*s+v*r)*D.g+v*s*D.j,r^2*D.f+2*r*s*D.g+s^2*D.j,0⟩

structure Tests (E : Data) : Prop where
  res : D.res = 0 → E.res = 0
  prop : D.Proportional → E.Proportional
  rank : D.Δ = 0 → E.Δ = 0
  mix : D.Δ = 0 → D.mix = 0 → E.mix = 0
  det : D.Δ = 0 → D.mix = 0 → D.δ = 0 → E.δ = 0
  aligned : D.Aligned → E.Aligned
  tangent : D.Tangent → E.Tangent
  null : D.Null → E.Null
  empty : D.Empty → E.Empty

variable {D E G : Data}

theorem Tests.trans (h : Tests D E) (k : Tests E G) : Tests D G :=
  ⟨k.res ∘ h.res,k.prop ∘ h.prop,k.rank ∘ h.rank,fun a b ↦ k.mix (h.rank a) (h.mix a b),
    fun a b c ↦ k.det (h.rank a) (h.mix a b) (h.det a b c),k.aligned ∘ h.aligned,
    k.tangent ∘ h.tangent,k.null ∘ h.null,k.empty ∘ h.empty⟩

variable (D) (x y z : ℂ)

theorem move_aligned (h : D.Aligned) : (D.move x y z).Aligned := by
  obtain ⟨hΔ,h₁,h₂⟩ := h
  unfold Δ at hΔ
  refine ⟨hΔ,?_,?_⟩ <;> simp only [move]
  · linear_combination x*h₁ - z*hΔ
  linear_combination x*h₂ + y*hΔ

theorem move_tests : Tests D (D.move x y z) := by
  refine ⟨id,id,id,fun _ ↦ id,fun _ _ ↦ id,D.move_aligned x y z,?_,id,id⟩
  rintro ⟨ha,hm,hp⟩
  refine ⟨D.move_aligned x y z ha,hm,?_⟩
  obtain ⟨hΔ,h₁,h₂⟩ := ha
  simp only [move,perp,mix,Δ] at hp hm hΔ ⊢
  linear_combination x^2*hp + (2*x*(y*D.a+z*D.b)+y^2*D.c+2*y*z*D.d+z^2*D.l)*hm
    - (y^2*D.f+2*y*z*D.g+z^2*D.j)*hΔ
    + 2*x*(y*D.g+z*D.j)*h₁ - 2*x*(y*D.f+z*D.g)*h₂

theorem output_aligned (h : D.Aligned) : (D.output x y z).Aligned := by
  obtain ⟨hΔ,h₁,h₂⟩ := h
  refine ⟨?_,?_,?_⟩ <;> simp only [output,Δ] at hΔ ⊢
  · linear_combination x^2*hΔ
  · linear_combination x^2*h₁
  linear_combination x^2*h₂

theorem output_tests : Tests D (D.output x y z) := by
  have h₁ : (D.output x y z).Δ = x^2*D.Δ := by simp only [output,Δ];ring
  have h₂ : (D.output x y z).mix = 2*x*y*D.Δ + x*z*D.mix := by simp only [output,mix,Δ];ring
  have h₃ : (D.output x y z).δ = y^2*D.Δ + y*z*D.mix + z^2*D.δ := by
    simp only [output,δ,mix,Δ];ring
  refine ⟨?_,?_,?_,?_,?_,D.output_aligned x y z,?_,?_,?_⟩
  · intro h
    rw [res,h₁,h₂,h₃]
    unfold res at h
    linear_combination x^2*z^2*h
  · rintro ⟨ha,hb,hc⟩
    simp only [Proportional,output]
    refine ⟨?_,?_,?_⟩
    · linear_combination x*z*ha
    · linear_combination x*z*hb
    linear_combination x*z*hc
  · intro h;simp [h₁,h]
  · intro h k;simp [h₂,h,k]
  · intro h k l;simp [h₃,h,k,l]
  · rintro ⟨ha,hm,hp⟩
    refine ⟨D.output_aligned x y z ha,by simp [h₂,ha.1,hm],?_⟩
    obtain ⟨_,h₄,h₅⟩ := ha
    simp only [output,perp] at hp ⊢
    linear_combination x^2*(z*hp + y*D.a*h₅ - y*D.b*h₄)
  · rintro ⟨a,b,c⟩;simp [output,Null,a,b,c]
  rintro ⟨⟨a,b,c⟩,d,f,g⟩;simp [output,Empty,Null,a,b,c,d,f,g]

variable (u v r s : ℂ)

theorem pull_det : (D.pull u v r s).Δ = (u*s-v*r)^2*D.Δ := by simp only [pull,Δ];ring

theorem pull_mix : (D.pull u v r s).mix = (u*s-v*r)^2*D.mix := by simp only [pull,mix];ring

theorem pull_detT : (D.pull u v r s).δ = (u*s-v*r)^2*D.δ := by simp only [pull,δ];ring

theorem pull_perp : (D.pull u v r s).perp = (u*s-v*r)^2*D.perp := by
  simp only [pull,perp];ring

theorem pull_aligned (h : D.Aligned) : (D.pull u v r s).Aligned := by
  obtain ⟨hΔ,h₁,h₂⟩ := h
  refine ⟨by rw [pull_det,hΔ,mul_zero],?_,?_⟩ <;> simp only [pull]
  · linear_combination (u*s-v*r)*(u*h₁ + v*h₂)
  linear_combination (u*s-v*r)*(r*h₁ + s*h₂)

theorem pull_prop (h : D.Proportional) : (D.pull u v r s).Proportional := by
  obtain ⟨a,b,c⟩ := h
  simp only [Proportional,pull]
  refine ⟨?_,?_,?_⟩
  · linear_combination (u*s-v*r)*(u^2*a + u*v*b + v^2*c)
  · linear_combination (u*s-v*r)*(2*u*r*a + (u*s+v*r)*b + 2*v*s*c)
  linear_combination (u*s-v*r)*(r^2*a + r*s*b + s^2*c)

theorem pull_tests : Tests D (D.pull u v r s) := by
  refine ⟨?_,D.pull_prop u v r s,?_,?_,?_,D.pull_aligned u v r s,?_,?_,?_⟩
  · intro h
    rw [res,pull_det,pull_detT,pull_mix]
    unfold res at h
    linear_combination (u*s-v*r)^4*h
  · intro h;rw [pull_det,h,mul_zero]
  · intro _ h;rw [pull_mix,h,mul_zero]
  · intro _ _ h;rw [pull_detT,h,mul_zero]
  · rintro ⟨a,b,c⟩
    exact ⟨D.pull_aligned u v r s a,by rw [pull_mix,b,mul_zero],by rw [pull_perp,c,mul_zero]⟩
  · rintro ⟨a,b,c⟩;simp [pull,Null,a,b,c]
  rintro ⟨⟨a,b,c⟩,d,f,g⟩;simp [pull,Empty,Null,a,b,c,d,f,g]

end Data

end FiniteHilbert.Nine
