import FiniteHilbert.QuarticTables

/-!
# Classifying rational quartics without factoring

All five entries are binomial coordinates, with the two factors
4 and the factor 6 suppressed.
-/

namespace FiniteHilbert.TerminalQuartic

@[ext] structure Input where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  deriving Repr, DecidableEq

namespace Input

noncomputable def cast (x : Input) : Q := ⟨x.a,x.b,x.c,x.d,x.e⟩

def shear (x : Input) (s : ℚ) : Input :=
  ⟨x.a+4*s*x.b+6*s^2*x.c+4*s^3*x.d+s^4*x.e,
    x.b+3*s*x.c+3*s^2*x.d+s^3*x.e,x.c+2*s*x.d+s^2*x.e,x.d+s*x.e,x.e⟩

theorem cast_shear (x : Input) (s : ℚ) :
    (x.shear s).cast = x.cast.shear s := by
  ext <;> simp [cast,shear,Q.shear]

def read (x : Input) : Label :=
  centeredLabel (x.a*x.c-x.b^2) (x.a^2*x.d-3*x.a*x.b*x.c+2*x.b^3)
    (x.a^3*x.e-4*x.a^2*x.b*x.d+6*x.a*x.b^2*x.c-3*x.b^4)

variable {X : Classes H} {x : Input}

theorem read_correct (h : Has X.out.val x.cast) (ha : x.a ≠ 0) :
    X = diagram x.read.vertex := by
  apply centeredLabel_correct
  have h' := center_has h (by exact_mod_cast ha : (x.a : ℂ) ≠ 0)
  simpa [cast,Q.minor,Q.squareTest,Q.last] using h'

def choose (x : Input) : ℚ :=
  if (x.shear 0).a ≠ 0 then 0 else
  if (x.shear 1).a ≠ 0 then 1 else
  if (x.shear (-1)).a ≠ 0 then -1 else
  if (x.shear 2).a ≠ 0 then 2 else -2

theorem choose_ne (h : x.cast ≠ 0) : (x.shear x.choose).a ≠ 0 := by
  unfold choose
  split_ifs with h₀ h₁ h₂ h₃
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  intro h₄
  apply h
  simp only [ne_eq,not_not,shear] at h₀ h₁ h₂ h₃ h₄
  have ha : x.a = 0 := by linear_combination h₀
  have hb : x.b = 0 := by linear_combination (8*h₁-8*h₂-h₃+h₄)/48
  have hc : x.c = 0 := by linear_combination (-30*h₀+16*h₁+16*h₂-h₃-h₄)/144
  have hd : x.d = 0 := by linear_combination (-2*h₁+2*h₂+h₃-h₄)/48
  have he : x.e = 0 := by linear_combination (6*h₀-4*h₁-4*h₂+h₃+h₄)/24
  change x.cast = ⟨0,0,0,0,0⟩
  simp [cast,ha,hb,hc,hd,he]

def classify (x : Input) : Option Label :=
  if (x.shear x.choose).a = 0 then none else some (x.shear x.choose).read

theorem classify_none : x.classify = none ↔ x.cast = 0 := by
  rw [classify]
  split
  next h => exact iff_of_true rfl (by_contra fun hn ↦ choose_ne hn h)
  next hn =>
    refine iff_of_false (by simp) fun he ↦ hn ?_
    have he' := congrArg Q.a (cast_shear x x.choose)
    rw [he] at he'
    change ((x.shear x.choose).a : ℂ) = _ at he'
    change ((x.shear x.choose).a : ℂ) = Q.a (Q.shear ⟨0,0,0,0,0⟩ _) at he'
    simpa [Q.shear] using he'

theorem classify_correct (h : Has X.out.val x.cast) :
    ∃ l, x.classify = some l ∧ X = diagram l.vertex := by
  have hn := choose_ne (h.ne_zero X.out.property)
  rw [classify,if_neg hn]
  exact ⟨_,rfl,read_correct (by rw [cast_shear]; exact h.shear _) hn⟩

end Input


namespace Input

variable {x y : Input} {l : Label} {X : Classes H}

theorem classify_iff :
    x.classify = some l ↔ Has (diagram l.vertex).out.val x.cast := by
  constructor
  · intro h
    have hn : x.cast ≠ 0 := fun he ↦ by
      rw [classify_none.mpr he] at h
      contradiction
    obtain ⟨a,ha,_⟩ := exists_unique hn
    obtain ⟨m,hm,rfl⟩ := classify_correct ha
    obtain rfl := Option.some.inj (h.symm.trans hm)
    exact ha
  intro h
  obtain ⟨m,hm,he⟩ := classify_correct h
  obtain rfl := Label.injective (diagram.injective he)
  exact hm

theorem class_iff (h : x.classify = some l) :
    Has X.out.val x.cast ↔ X = diagram l.vertex := by
  have he := classify_iff.mp h
  refine ⟨fun hx ↦ ?_,fun h' ↦ h'.symm ▸ he⟩
  exact (exists_unique (he.ne_zero (diagram _).out.property)).unique hx he

theorem same_class_iff (hn : x.cast ≠ 0) :
    x.classify = y.classify ↔ ∃ a : Classes H, Has a.out.val x.cast ∧ Has a.out.val y.cast := by
  constructor
  · intro he
    cases hx : x.classify with
    | none => exact (hn (classify_none.mp hx)).elim
    | some l => exact ⟨_,classify_iff.mp hx,classify_iff.mp (he.symm.trans hx)⟩
  rintro ⟨a,hx,hy⟩
  obtain ⟨l,hl,rfl⟩ := classify_correct hx
  exact hl.trans (classify_iff.mpr hy).symm

theorem table_correct (h : x.classify = some l) :
    l.table.Represents X ↔ Has X.out.val x.cast := by
  rw [class_iff h]
  exact ⟨fun ht ↦ ht.unique l.correct,fun he ↦ he.symm ▸ l.correct⟩

end Input

end FiniteHilbert.TerminalQuartic
