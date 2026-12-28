import FiniteHilbert.CubicPlaneLabel

/-!
# Recovery from ten ordinary coefficients, including every singular input

The output records the affine rank, the two Hessian scalars and a nonzero
sample. The label depends only on the projective invariant and the rank.
-/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

structure Probe where
  index : Fin 10
  dimension : ℕ
  i : ℚ
  j : ℚ
  deriving Repr, DecidableEq

def Probe.label (p : Probe) := code p.dimension (key p.i p.j)

def probe (c : Data ℚ) : Option Probe :=
  let f := polynomial c
  (ExactRank.pivot (fun i : Fin 10 ↦ f (grid i))).map fun i ↦
    let h := recover f (grid i)
    ⟨i,rowRank f,h.1,h.2⟩

def classify (c : Data ℚ) : Option Label := (probe c).map Probe.label

noncomputable def equation (c : Data ℚ) : W relH := make (ExactRank.extend c)

variable {c : Data ℚ} {p : Probe}

theorem probe_none : probe c = none ↔ c = 0 := by
  simp only [probe,Option.map_eq_none_iff,ExactRank.pivot_none]
  constructor
  · intro he
    rw [← grid_injective c,he]
    funext i
    fin_cases i <;> dsimp [interpolate] <;> ring
  rintro rfl
  funext i
  simp [polynomial]

theorem classify_none : classify c = none ↔ c = 0 := by
  rw [classify,Option.map_eq_none_iff,probe_none]

theorem equation_ne : equation c ≠ 0 ↔ c ≠ 0 := by
  rw [Ne,Ne,← probe_none,probe,Option.map_eq_none_iff,ExactRank.pivot_none,
    ← ne_eq,← ne_eq,equation,make_ne_zero,Function.ne_iff]
  apply exists_congr
  intro i
  have he := extends_make c (grid i)
  rw [change_grid,make_eval] at he
  rw [← he,Pi.zero_apply]
  simp

theorem probe_spec (h : probe c = some p) :
    ∃ hz : equation c ≠ 0,
      polynomial c (grid p.index) ≠ 0 ∧
      p.dimension = fiberDimension (relShape.point hz) + 1 ∧
      Values (evaluate (equation c)) p.i p.j := by
  have hz := (equation_ne (c := c)).mpr (mt probe_none.mpr (by simp [h]))
  obtain ⟨w,hw⟩ := eval_listed hz
  obtain ⟨r,_,hv⟩ := w.signature.orbit hw.symm
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  have he : polynomial c (grid x) ≠ 0 := ExactRank.pivot_ne hx
  obtain ⟨hi,hj⟩ := recover_correct (extends_make c) hv he
  refine ⟨hz,he,rank_correct (extends_make c) hz,?_⟩
  simpa only [hi,hj] using hv

theorem probe_correct (h : probe c = some p) (hz : equation c ≠ 0) :
    relShape.point hz = diagram p.label.vertex := by
  obtain ⟨_,_,hr,hv⟩ := probe_spec h
  obtain ⟨v,he⟩ := eval_listed hz
  have hc := (class_iff hz v).mpr he
  rw [hc,dimensions] at hr
  obtain ⟨r,hne,hv'⟩ := v.signature.orbit he.symm
  obtain ⟨h₁,h₂⟩ := hv.unique hv' (eval_ne_iff.mpr hz)
  have hk : castKey (key p.i p.j) = v.key := by
    rw [key_cast,h₁,h₂,keyOf_scale _ _ hne,v.read_key]
  rw [Probe.label,hr,code_correct hk]
  exact hc

theorem classify_iff (l : Label) :
    classify c = some l ↔
      ∃ hz : equation c ≠ 0, relShape.point hz = diagram l.vertex := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hz,_⟩ := probe_spec hp
    exact ⟨hz,probe_correct hp hz⟩
  rintro ⟨hz,he⟩
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (mt probe_none.mp (equation_ne.mp hz))
  have hl := Label.injective (diagram.injective ((probe_correct hp hz).symm.trans he))
  rw [classify,hp,Option.map_some,hl]

theorem dual_classify_iff (l : Label) :
    classify c = some l ↔
      ∃ hz : equation c ≠ 0, polarPair.dual (relShape.point hz) = dualDiagram l.vertex := by
  rw [classify_iff]
  apply exists_congr
  intro hz
  exact (polarPair.dualEquiv.injective.eq_iff).symm

end FiniteHilbert.TernaryCubic.Input
