import FiniteHilbert.TernaryValues

/-!
# Extracting binary forms under a specialization

A fixed coordinate on the socle line extracts the seven coefficients.
On the source orbit the two transverse vectors are arbitrary vectors in
the moving annihilator. Allowing singular changes suffices for testing
identities, so no choice of invertible frame is needed.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Twelve
open Spine

structure Change where
  p : ℂ
  q : ℂ
  r : ℂ
  s : ℂ
  t : ℂ
  i : ℂ
  j : ℂ
  l : ℂ

def Pair.change (C : Pair) (g : Change) : Pair :=
  ⟨C.val g.p g.q g.p g.q 0 g.p g.q * g.l,
   C.val g.p g.q g.p g.q 0 g.r g.s * g.l,
   C.val g.p g.q g.r g.s 0 g.r g.s * g.l,
   C.val g.r g.s g.r g.s 0 g.r g.s * g.l,
   C.val g.p g.q g.p g.q g.t g.i g.j * g.l,
   C.val g.p g.q g.r g.s g.t g.i g.j * g.l,
   C.val g.r g.s g.r g.s g.t g.i g.j * g.l⟩

variable {e m : ℕ} {B : BasisAt e m} {C D : Pair}

def extract (β : Law m) (x y z : Vec m) (k : Fin m) (d : ℂ) : Pair :=
  ⟨tri β y y y k*d,tri β y y z k*d,tri β y z z k*d,tri β z z z k*d,
    tri β y y x k*d,tri β y z x k*d,tri β z z x k*d⟩

theorem extract_poly {F G : Law m → Vec m} (hF : PolyVector F) (hG : PolyVector G)
    (x : Vec m) (k : Fin m) (d : ℂ) :
    CoeffPoly (PolyOn lawCoordinates) (fun z ↦ extract z x (F z) (G z) k d) := by
  have hx := PolyVector.const x
  have hd := PolyOn.const (lawCoordinates (d := m)) d
  exact ⟨(((hF.mul hF).mul hF) k).mul hd,(((hF.mul hF).mul hG) k).mul hd,
    (((hF.mul hG).mul hG) k).mul hd,(((hG.mul hG).mul hG) k).mul hd,
    (((hF.mul hF).mul hx) k).mul hd,(((hF.mul hG).mul hx) k).mul hd,
    (((hG.mul hG).mul hx) k).mul hd⟩

theorem extract_self (he : 4 ≤ e) {k : Fin m} (hk : P B e k ≠ 0) :
    extract (law B D) (P B 1) (Y B) (Z B) k (P B e k)⁻¹ = D := by
  simp only [extract,yyy B D he,yyz B D he,yzz B D he,zzz B D he,yyx B D he,
    yzx B D he,zzx B D he,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_inv_cancel₀ hk,
    mul_one]

theorem extract_change (he : 4 ≤ e) {β : Law m} {g : Vec m ≃ₗ[ℂ] Vec m}
    (hg : ∀ u v, g (law B C u v) = β (g u) (g v))
    (x : Vec m) {y z : Vec m} (hy : y ∈ K B 3) (hz : z ∈ K B 3)
    (k : Fin m) (d : ℂ) : ∃ M, extract β (g x) (g y) (g z) k d = C.change M := by
  obtain ⟨p,q,hp⟩ := decompose_K B he hy
  obtain ⟨r,s,hr⟩ := decompose_K B he hz
  obtain ⟨t,i,j,ht⟩ := decompose B x
  have hp' : front B y = (0 : ℂ) • P B 1 + p • Y B + q • Z B := by simpa using hp
  have hr' : front B z = (0 : ℂ) • P B 1 + r • Y B + s • Z B := by simpa using hr
  have hh (u v w) : tri β (g u) (g v) (g w) = g (tri (law B C) u v w) := by
    rw [tri,tri,hg,hg]
  refine ⟨⟨p,q,r,s,t,i,j,g (P B e) k*d⟩,?_⟩
  simp only [extract,hh,eval B C he hy hy hp hp hp',eval B C he hy hy hp hp hr',
    eval B C he hy hz hp hr hr',eval B C he hz hz hr hr hr',
    eval B C he hy hy hp hp ht,eval B C he hy hz hp hr ht,eval B C he hz hz hr hr ht,
    map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,Pair.change]

def PolynomialTest (f : Pair → ℂ) :=
  ∀ {m : ℕ} {F : Law m → Pair}, CoeffPoly (PolyOn lawCoordinates) F →
    PolyOn lawCoordinates (fun z ↦ f (F z))

theorem specialize (he : 4 ≤ e) (h : Degenerates (law B C) (law B D))
    {f : Pair → ℂ} (hp : PolynomialTest f) (hs : ∀ M, f (C.change M) = 0) : f D = 0 := by
  have hu := tail B C he
  have hv := tail B D he
  obtain ⟨F,hF,hf,hF'⟩ := hu.lift hv (K_mem B 3 .y)
  obtain ⟨G,hG,hg,hG'⟩ := hu.lift hv (K_mem B 3 .z)
  obtain ⟨k,hk⟩ : ∃ k, P B e k ≠ 0 := Function.ne_iff.mp (P_ne B (by omega))
  have hp' := hp (extract_poly hF hG (P B 1) k (P B e k)⁻¹)
  have hD : extract (law B D) (P B 1) (F (law B D)) (G (law B D)) k (P B e k)⁻¹ = D := by
    rw [hf,hg]; exact extract_self he hk
  rw [← hD]
  apply h.zero hp'
  rintro β ⟨g,hg'⟩
  obtain ⟨x,hx⟩ := g.surjective (P B 1)
  obtain ⟨y,hy,hy'⟩ := hF' _ g hg'
  obtain ⟨z,hz,hz'⟩ := hG' _ g hg'
  obtain ⟨M,hm⟩ := extract_change he hg' x hy hz k (P B e k)⁻¹
  rw [hx,hy',hz'] at hm
  exact (congrArg f hm).trans (hs M)

end FiniteHilbert.Twelve
