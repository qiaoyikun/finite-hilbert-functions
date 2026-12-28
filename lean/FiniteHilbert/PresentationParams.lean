import FiniteHilbert.PresentationSpace

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

/-!
# Evaluating words in a varying law

A parameter consists of a law, images of generators and a translation
of the unit. The latter lets us work with any quotient frame. We keep
the evaluated linear map in the parameter so its kernel is canonical.
-/

structure Param (H : HF) where
  b : Locus H
  L : BottomMap H
  compat : Compatible H b.val L

abbrev Input (H : HF) := LawIndex (radicalDim H) ⊕ GeneratorIndex H
abbrev InputPoly (H : HF) := MvPolynomial (Input H) ℂ

variable {H : HF}

def input (t : Param H) : Input H → ℂ :=
  Sum.elim (lawCoordinates t.b.val) (generatorData t.L)

theorem vary (b : Locus H) (v : GeneratorIndex H → ℂ) :
    ∃ t : Param H, t.b = b ∧ generatorData t.L = v := by
  obtain ⟨L,h,hv,h1⟩ := exists_compatible b.property
    (fun i j ↦ v (some i,j)) (fun j ↦ v (none,j))
  refine ⟨⟨b,L,h⟩,rfl,?_⟩
  funext ⟨i,j⟩
  cases i with
  | none => exact congrFun h1 j
  | some i => exact congrFun (hv i) j

structure Maps (t : Param H) (K : Space H) : Prop where
  presents : Presents H t.b.val K.J
  surj : Function.Surjective (wide H t.L)
  kernel : ∀ x, wide H t.L x = 0 ↔ x ∈ K.J

variable {t : Param H} {K J : Space H} {u : Marks H} {q : QuotMap H}

theorem Maps.unique (h : Maps t K) (h' : Maps t J) : K = J :=
  Space.ext (Ideal.ext fun x ↦ (h.kernel x).symm.trans (h'.kernel x))

theorem Maps.class_eq (h : Maps t K) : classOf K = ofLaw t.b :=
  classOf_eq h.presents

theorem Maps.good (h : Maps t K) (hn : Normalized K u q) : GoodFrame u t.L := by
  refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp ?_))
  intro v
  obtain ⟨x,rfl⟩ := h.surj v
  exact ⟨q x,(wide_eq_frame hn.1 hn.2 h.kernel x).symm⟩

theorem good_maps (h : GoodFrame u t.L) :
    ∃ K q, Maps t K ∧ Normalized K u q := by
  have hs := goodFrame_surjective h
  obtain ⟨J,hp,hk⟩ := compatible_presents t.b.property t.compat hs
  obtain ⟨q,hq,hkq⟩ := exists_frame_chart h hk
  exact ⟨⟨J,hp.2.1⟩,q,⟨hp,hs,hk⟩,hq,hkq⟩

theorem Normalized.lift (hn : Normalized K u q)
    {r : FrameIndex H → ℂ} (hr : (frame u r).det ≠ 0) :
    ∃ t, Maps t K ∧ rows u t.L = r := by
  obtain ⟨L,hL,hl⟩ := exists_chart_frame K.mem hn.1 hn.2 r hr
  have hg : GoodFrame u L := by unfold GoodFrame; rwa [hL]
  have hs := goodFrame_surjective hg
  obtain ⟨b,hp,hc⟩ := exists_law_of_wide K.mem hs hl
  exact ⟨⟨⟨b,hp.1⟩,L,hc⟩,⟨hp,hs,hl⟩,hL⟩

theorem has_param (K : Space H) : ∃ t, Maps t K := by
  obtain ⟨u,q,hn⟩ := has_chart K
  obtain ⟨_,hr⟩ := exists_frame K.mem hn.1 hn.2
  obtain ⟨t,h,_⟩ := hn.lift hr
  exact ⟨t,h⟩

theorem poly_bottom {Ω ι : Type} {x : Ω → ι → ℂ} (f : Ω → Param H)
    (h : ∀ i, PolyOn x (fun t ↦ input (f t) i)) (a j) :
    PolyOn x (fun t ↦ (f t).L a j) :=
  polyOn_bottom x (fun t ↦ (f t).b.val) (fun t ↦ (f t).L)
    (fun t ↦ (f t).compat) (fun i ↦ h (.inl i))
    (fun i k ↦ h (.inr (some i,k))) (fun k ↦ h (.inr (none,k))) a j

def det (u : Marks H) (t : Param H) : ℂ := (frame u (rows u t.L)).det

theorem poly_det (u : Marks H) : PolyOn input (det u) :=
  PolyOn.det (M := fun t : Param H ↦ frame u (rows u t.L))
    (polyOn_frame u (fun t : Param H ↦ rows u t.L)
      (fun j ↦ poly_bottom id (PolyOn.coord input) (u j.1) j.2))

end FiniteHilbert.Presentation
