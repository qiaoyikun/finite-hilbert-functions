import FiniteHilbert.DefectJets

/-!
# The intrinsic quadratic and residual cubic

An isomorphism changes the quadratic form by an invertible substitution
and a nonzero scalar. On its radical the cubic changes by the same data.
-/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Eleven

variable (B : Frame) {C D : Coeff} {g : R ≃ₗ[ℂ] R}

def first (u : R) : V →ₗ[ℂ] ℂ :=
  jet B X 1 u • LinearMap.fst _ _ _ +
    jet B Y 1 u • (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _) +
    jet B Z 1 u • (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

theorem first_apply (u : R) (w : V) : first B u w = jet B w 1 u := by
  have h : jet B w 1 = w.1 • jet B X 1 + w.2.1 • jet B Y 1 + w.2.2 • jet B Z 1 := by
    apply B.ext
    intro i
    cases i <;> simp [jet_basis,X,Y,Z,size,xp,yp,zp,mon]
  rw [h]
  simp [first,mul_comm]

def tangent (g : R ≃ₗ[ℂ] R) :=
  (first B (g (B .x))).prod ((first B (g (B .y))).prod (first B (g (B .z))))

theorem tangent_apply (g : R ≃ₗ[ℂ] R) (w : V) : tangent B g w =
    (jet B w 1 (g (B .x)),jet B w 1 (g (B .y)),jet B w 1 (g (B .z))) :=
  congrArg₂ Prod.mk (first_apply _ _ _) (congrArg₂ Prod.mk (first_apply _ _ _) (first_apply _ _ _))

def Transport (C D : Coeff) (g : R ≃ₗ[ℂ] R) :=
  ∀ u v, g (law B C u v) = law B D (g u) (g v)

theorem surj (h : Transport B C D g) : Function.Surjective (tangent B g) := by
  rw [← LinearMap.injective_iff_surjective,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  rw [tangent_apply] at hw
  have hc : powerFromOne (law B C) 1 ≤ LinearMap.ker ((jet B w 1).comp g.toLinearMap) := by
    rw [powerFromOne]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,_,rfl⟩
    exact (congrArg (jet B w 1) (h x y)).trans (jet_one _ _ _ _ _)
  have he : (jet B w 1).comp g.toLinearMap = 0 := by
    apply B.ext
    intro i
    by_cases hi : size i = 1
    · have ha : i = .x ∨ i = .y ∨ i = .z := by
        cases i <;> simp_all only [size,xp,yp,zp] <;> first | omega | simp
      rcases ha with rfl|rfl|rfl
      · exact congrArg Prod.fst hw
      · exact congrArg (fun v : V ↦ v.2.1) hw
      exact congrArg (fun v : V ↦ v.2.2) hw
    apply hc
    rw [powers]
    have h := (bounds i).2.1
    exact Words.word_mem _ _ _ (by unfold wt; omega)
  have hz (i) : jet B w 1 (B i) = 0 := by
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      LinearMap.zero_apply] using DFunLike.congr_fun he (g.symm (B i))
  have hx := hz .x
  have hy := hz .y
  have hz' := hz .z
  simp [jet_basis,size,mon,xp,yp,zp] at hx hy hz'
  exact Prod.ext hx (Prod.ext hy hz')

def Relation (D C : Coeff) (x y z : R) :=
  let μ := law B D
  μ x x + C.i • μ y y + C.j • μ z z =
    C.a • μ (μ y y) y + (3*C.c) • μ (μ y z) z + C.d • μ (μ z z) z

theorem relation (C : Coeff) : Relation B C C (B .x) (B .y) (B .z) := by
  unfold Relation
  dsimp only
  have H : law B C (B .x) (B .x) =
      (-C.i) • B .yy + (-C.j) • B .zz + C.a • B .yyy + (3*C.c) • B .yzz + C.d • B .zzz := by
    rw [law_basis];rfl
  rw [H,show law B C (B .y) (B .y) = B .yy from law_basis _ _ _ _,
    show law B C (B .z) (B .z) = B .zz from law_basis _ _ _ _,
    show law B C (B .y) (B .z) = B .yz from law_basis _ _ _ _,
    show law B C (B .yy) (B .y) = B .yyy from law_basis _ _ _ _,
    show law B C (B .yz) (B .z) = B .yzz from law_basis _ _ _ _,
    show law B C (B .zz) (B .z) = B .zzz from law_basis _ _ _ _]
  simp only [neg_smul]
  abel

theorem Transport.relation (h : Transport B C D g) :
    Relation B D C (g (B .x)) (g (B .y)) (g (B .z)) := by
  have he := congrArg g (Eleven.relation B C)
  simp only [map_add,map_smul,show ∀ x y, g (law B C x y) = law B D (g x) (g y) from h] at he
  exact he

theorem Transport.q (h : Transport B C D g) (w : V) :
    quad C (tangent B g w) = quad C (tangent B g X) * quad D w := by
  have hr := h.relation B
  dsimp only [Relation] at hr
  have he := congrArg (jet B w 2) hr
  simp only [map_add,map_smul,smul_eq_mul,jet_two,jet_one] at he
  simp only [quad,tangent_apply]
  unfold quad at he
  linear_combination he

def Radical (C : Coeff) (w : V) : Prop := w.1 = 0 ∧ C.i*w.2.1 = 0 ∧ C.j*w.2.2 = 0

theorem rad_iff {w : V} :
    Radical C w ↔ ∀ x, quad C (w+x) = quad C x := by
  constructor
  · rintro ⟨hx,hy,hz⟩ x
    simp only [quad,Prod.fst_add,Prod.snd_add,hx]
    linear_combination (w.2.1+2*x.2.1)*hy + (w.2.2+2*x.2.2)*hz
  intro h
  have h0 := h 0
  have hx := h X
  have hy := h Y
  have hz := h Z
  simp [X,Y,Z,quad] at h0 hx hy hz
  refine ⟨?_,?_,?_⟩
  · linear_combination (hx-h0)/2
  · linear_combination (hy-h0)/2
  linear_combination (hz-h0)/2

theorem Transport.rad (h : Transport B C D g) {w : V} (hw : Radical D w) :
    Radical C (tangent B g w) := by
  apply rad_iff.mpr
  intro x
  obtain ⟨u,rfl⟩ := surj B h x
  rw [← map_add,h.q B,h.q B u,rad_iff.mp hw]

theorem Transport.c (h : Transport B C D g) {w : V} (hw : Radical D w) :
    cubic C (tangent B g w) = quad C (tangent B g X) * cubic D w := by
  have hq : quad D w = 0 := by simpa [show quad D 0 = 0 by simp [quad]] using rad_iff.mp hw 0
  have hr := h.relation B
  dsimp only [Relation] at hr
  have he := congrArg (jet B w 3) hr
  rw [map_add,map_add,map_smul,map_smul,map_add,map_add,map_smul,map_smul,map_smul,
    jet_triple _ _ _ hq,jet_triple _ _ _ hq,jet_triple _ _ _ hq,
    jet_three _ _ _ hq,jet_three _ _ _ hq,jet_three _ _ _ hq] at he
  simp only [smul_eq_mul] at he
  have ha := h.rad B hw
  rw [tangent_apply,Radical] at ha
  obtain ⟨hx,hy,hz⟩ := ha
  rw [cubic,quad,tangent_apply,tangent_apply]
  linear_combination -he + 2*jet B w 2 (g (B .x))*hx +
    2*jet B w 2 (g (B .y))*hy + 2*jet B w 2 (g (B .z))*hz

structure Equivalent (C D : Coeff) (G : V →ₗ[ℂ] V) (a : ℂ) : Prop where
  onto : Function.Surjective G
  nz : a ≠ 0
  q : ∀ w, quad C (G w) = a*quad D w
  rad : ∀ {w}, Radical D w → Radical C (G w)
  c : ∀ {w}, Radical D w → cubic C (G w) = a*cubic D w

theorem equivalent (h : law B D ∈ lawOrbit (law B C)) : ∃ G a, Equivalent C D G a := by
  obtain ⟨g,hg⟩ := h
  have ht : Transport B C D g := hg
  refine ⟨tangent B g,_,surj B ht,?_,ht.q B,ht.rad B,ht.c B⟩
  obtain ⟨w,hw⟩ := surj B ht X
  intro hz
  have he := ht.q B w
  rw [hw,hz] at he
  simp [X,quad] at he

end FiniteHilbert.Eleven
