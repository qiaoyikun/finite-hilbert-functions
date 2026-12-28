import FiniteHilbert.PlaneRationalRank

/-! Six entries suffice to evaluate the Hessian on the whole pencil. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

variable {f : Triple ℚ → ℚ} {F : V → ℂ}

structure Jet where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  g : ℚ

def Jet.entry (m : Jet) (i j : Fin 3) : ℚ :=
  !![m.a,m.b,m.c;m.b,m.d,m.e;m.c,m.e,m.g] i j

def Jet.hess (m : Jet) : ℚ :=
  (m.a*m.d*m.g - m.a*m.e^2 - m.b^2*m.g + 2*m.b*m.c*m.e - m.c^2*m.d)/24

def Jet.combine (x y : Jet) (s : ℚ) : Jet :=
  ⟨x.a+s*y.a,x.b+s*y.b,x.c+s*y.c,x.d+s*y.d,x.e+s*y.e,x.g+s*y.g⟩

def entries (f : Triple ℚ → ℚ) (x : Triple ℚ) : Jet :=
  let t := f x
  let p (i : Fin 3) := f (axis i) - f (x+axis i)
  let b (i j : Fin 3) := f (x+axis i+axis j) - f (axis i+axis j) + t + p i + p j
  ⟨b 0 0,b 0 1,b 0 2,b 1 1,b 1 2,b 2 2⟩

def hessian (f : Triple ℚ → ℚ) (x : Triple ℚ) : ℚ := (entries f x).hess

def Jet.Matches (m : Jet) (F : V → ℂ) (x : V) : Prop :=
  ∀ i j, (m.entry i j : ℂ) = jet F x i j

theorem Jet.Matches.det {m : Jet} {x : V} (h : m.Matches F x) : (m.hess:ℂ) = Hess F x := by
  unfold Jet.Matches at h
  rw [Hess,Matrix.det_fin_three]
  simp only [← h]
  simp [Jet.hess,Jet.entry]
  ring

theorem axis_base (i : Fin 3) : axis i = base i := by fin_cases i <;> simp [axis,base]

theorem diff_symm (F : V → ℂ) (x u v) : diff F x u v = diff F x v u := by
  simp only [diff,add_assoc,add_comm u v]
  ring

theorem entries_match (h : Extends f F) (x : Triple ℚ) :
    (entries f x).Matches F (changeBase x) := by
  have he (i j : Fin 3) : (↑(f (x+axis i+axis j) - f (axis i+axis j) + f x +
      (f (axis i) - f (x+axis i)) + (f (axis j) - f (x+axis j))) : ℂ) =
      diff F (changeBase x) (base i) (base j) := by
    unfold Extends at h
    simp only [Rat.cast_add,Rat.cast_sub,h,change_add,change_axis,axis_base,diff]
    ring
  intro i j
  change _ = diff _ _ _ _
  fin_cases i <;> fin_cases j
  all_goals first | exact he _ _ | rw [diff_symm]; exact he _ _

theorem extends_hessian (h : Extends f F) : Extends (hessian f) (Hess F) :=
  fun x ↦ (entries_match h x).det

theorem Jet.combine_entry (m n : Jet) (s : ℚ) (i j) :
    (m.combine n s).entry i j = m.entry i j + s*n.entry i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem Jet.Matches.pencil {x : V} {m n : Jet}
    (h : m.Matches F x) (hn : n.Matches (Hess F) x) (s : ℚ) :
    (m.combine n s).Matches (TernaryCubic.pencil F s) x := by
  intro i j
  rw [Jet.combine_entry,Rat.cast_add,Rat.cast_mul,h i j,hn i j]
  simp only [jet,Matrix.of_apply,diff,TernaryCubic.pencil]
  ring

def recover (f : Triple ℚ → ℚ) (x : Triple ℚ) : ℚ × ℚ :=
  let z := f x
  let m := entries f x
  let n := entries (hessian f) x
  let p := fun s ↦ (m.combine n s).hess
  let a := p 1
  let b := p (-1)
  let i := (p 2 - p (-2) - 8*(a-b))/12
  let j := (2*i*m.hess-z*(a+b-2*m.hess))/6
  (i/z,j/z^2)

theorem recover_correct {i j : ℂ} (h : Extends f F) (hv : Values F i j)
    {x : Triple ℚ} (hx : f x ≠ 0) :
    ((recover f x).1:ℂ) = i ∧ ((recover f x).2:ℂ) = j := by
  have hm := entries_match h x
  have hn := entries_match (extends_hessian h) x
  have hh (s : ℚ) := (hm.pencil hn s).det
  have hz : F (changeBase x) ≠ 0 := by rw [← h x]; exact_mod_cast hx
  have hi := (hv (changeBase x)).1
  have hj := (hv (changeBase x)).2
  unfold readJ readI at hj
  unfold readI at hi
  simp only [recover,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_add,hh,hm.det,h x,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat]
  rw [hj,hi,mul_div_cancel_right₀ _ hz,mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]
  exact ⟨rfl,rfl⟩

end FiniteHilbert.TernaryCubic.Input
