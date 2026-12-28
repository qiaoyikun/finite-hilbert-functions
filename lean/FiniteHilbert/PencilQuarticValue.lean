import FiniteHilbert.PencilQuarticChart

/-! A single change of generators removes the condition on the first member. -/
noncomputable section
open HilbertModality Module FiniteHilbert.TerminalQuartic FiniteHilbert.SymSq
open FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

def shiftOutput (t : ℂ) : Module.End ℂ (Vec 2) where
  toFun z := ![z 0+t*z 1,z 1]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp
    ring
  map_smul' := by
    intro r y
    funext i
    fin_cases i <;> simp
    ring

theorem shift_bijective (t : ℂ) : Function.Bijective (shiftOutput t) := by
  have inv (a b : ℂ) (h : a+b=0) : Function.LeftInverse (shiftOutput a) (shiftOutput b) := by
    intro x
    funext i
    fin_cases i
    · change x 0 + b*x 1 + a*x 1 = x 0
      linear_combination x 1 * h
    · rfl
  exact ⟨(inv (-t) t (by ring)).injective,(inv t (-t) (by ring)).surjective⟩

theorem shift_value {n : ℕ} (A : Projection n 2) (t s : ℂ) :
    detAt n (law (pull A LinearMap.id (shiftOutput t))) 1 s =
    detAt n (law A) 1 (s+t) := by
  refine congrArg (fun f : Module.End ℂ (Vec n) ↦ (LinearMap.toMatrix' f).det) ?_
  refine LinearMap.ext fun x ↦ ?_
  rw [read_member,read_member]
  refine congrArg (Pi.basisFun ℂ (Fin n)).toDualEquiv.symm ?_
  refine LinearMap.ext fun y ↦ ?_
  change (1 : ℂ) * (tensor (pull A LinearMap.id (shiftOutput t)) x y) 0 +
    s * (tensor (pull A LinearMap.id (shiftOutput t)) x y) 1 =
    1 * (tensor A x y) 0 + (s+t) * (tensor A x y) 1
  rw [tensor_pull]
  change 1 * ((tensor A x y) 0 + t*(tensor A x y) 1) + s * (tensor A x y) 1 = _
  ring

variable {A : Projection 4 2} {x : Classes [1,4,2]} {q : Q} {k : ℂ}

theorem determinant_value (hx : law A ∈ orbit x) (hq : q ≠ 0) (hk : k ≠ 0)
    (he : ∀ s : ℂ, detAt 4 (law A) 1 s = k * (q.shear s).a) :
    ∃ v, HasDet x v ∧ Has (TerminalQuartic.diagram v).out.val q := by
  obtain ⟨t,ht⟩ := nonzero_chart hq
  let B := pull A LinearMap.id (shiftOutput t)
  have hb : law B ∈ orbit x :=
    lawOrbit_trans hx (pull_invertible A (f := LinearMap.id) Function.bijective_id
      (shift_bijective t))
  have h0 : leading 4 (law B) = detAt 4 (law B) 1 0 := by
    simp only [leading,detAt,one_smul,zero_smul,add_zero]
  have hr : Regular (tensor B) first := by
    apply leading_iff.mp
    rw [h0,shift_value,zero_add,he]
    exact mul_ne_zero hk ht
  have hs (s : ℂ) : detAt 4 (law B) 1 s = k * ((q.shear t).shear s).a := by
    rw [shift_value,he]
    simp only [Q.shear]
    ring
  obtain ⟨v,hv,hh⟩ := det_chart hr hb hs
  exact ⟨v,hv,(shear_iff t).mp hh⟩

theorem from_value (hx : law A ∈ orbit x) (v : TerminalQuartic.Vertex) (hk : k ≠ 0)
    (he : ∀ s : ℂ, detAt 4 (law A) 1 s = k * (v.form.shear s).a) :
    HasDet x v := by
  obtain ⟨w,hw,hs⟩ := determinant_value hx v.nonzero hk he
  have h : w = v := TerminalQuartic.diagram.injective ((v.eq_iff _).mpr hs)
  exact h ▸ hw

end FiniteHilbert.Segre.Four
