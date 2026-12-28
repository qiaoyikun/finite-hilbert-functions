import FiniteHilbert.DefectNormal

/-! The six adjacent specializations in the seven-element chain. -/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Eleven

open HilbertModality.Ternary.Defect
variable {A : LocalModel} {a c d t : ℂ} (B : Frame)

theorem arc {i j : Fin 7} (D : ℂ → Coeff) (hp : Poly D)
    (ht : ∀ t, t ≠ 0 → ∀ {A}, maximal A^4 = ⊥ → Pres A (D t) → Pres A (rep i))
    (h0 : D 0 = rep j) : Degenerates (table B i) (table B j) := by
  unfold table
  rw [← h0]
  apply degenerates_of_curve (poly B hp) _ rfl
  intro t ht'
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ (mem B (D t))
  have w := ht t ht' ha.2.2.1 (of_models B hm)
  exact (isomorphic_iff_lawOrbit (w.models B ha) hm).mp ⟨AlgEquiv.refl⟩

theorem form_iff : Pres A ⟨0,0,a,c,d⟩ ↔ Form A a 0 c d := by simp [Pres,Eqn,Form]

theorem collapse (ht : t ≠ 0) (h : Form A 1 0 (-(t^2)) (2*t^3)) :
    Form A 0 0 1 0 := by
  have hh : Form A 1 t 0 0 := by
    convert (h.flip.mix t).flip using 1 <;> ring
  have h' : Form A 0 0 t 0 := by
    convert (hh.mix (-1/(3*t))).flip using 1 <;> field_simp
  simpa only [mul_zero,inv_mul_cancel₀ ht] using h'.scale (inv_ne_zero ht)

theorem simple (ht : t ≠ 0) (h : Form A (t^6) 0 1 0) : Form A 1 0 1 0 := by
  convert ((h.scale (pow_ne_zero 2 (inv_ne_zero ht))).flip.scale ht).flip using 1 <;>
    field_simp
  ring

open ScalarCurve in
theorem step (i j : Fin 7) (h : i.val = j.val+1) :
    Degenerates (table B i) (table B j) := by
  have hc : ∀ i j : Fin 7, i.val = j.val+1 →
      i = 1 ∧ j = 0 ∨ i = 2 ∧ j = 1 ∨ i = 3 ∧ j = 2 ∨
      i = 4 ∧ j = 3 ∨ i = 5 ∧ j = 4 ∨ i = 6 ∧ j = 5 := by decide
  rcases hc i j h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine arc B (fun t ↦ ⟨0,0,t^3,0,0⟩)
      ⟨const 0,const 0,param.pow _,const 0,const 0⟩ ?_ (by simp [rep])
    intro t ht A _ hw
    apply form_iff.mpr
    simpa [ht,← mul_pow] using (form_iff.mp hw).scale (inv_ne_zero ht)
  · have hn : ScalarCurve (fun t ↦ -(t^2)) := by
      simpa only [neg_one_mul] using (const (-1)).mul (param.pow 2)
    refine arc B (fun t ↦ ⟨0,0,1,-(t^2),2*t^3⟩)
      ⟨const 0,const 0,const 1,hn,(const _).mul (param.pow _)⟩ ?_ (by simp [rep])
    intro t ht A _ hw
    exact form_iff.mpr (collapse ht (form_iff.mp hw))
  · refine arc B (fun t ↦ ⟨0,0,t^6,1,0⟩)
      ⟨const 0,const 0,param.pow _,const 1,const 0⟩ ?_ (by simp [rep])
    intro t ht A _ hw
    exact form_iff.mpr (simple ht (form_iff.mp hw))
  · refine arc B (fun t ↦ ⟨t^2,0,1,1,0⟩)
      ⟨param.pow _,const 0,const 1,const 1,const 0⟩ ?_ (by simp [rep])
    rintro t ht A hn ⟨x,y,z,g,he⟩
    have hp : y^2+3*z^2 ∈ maximal A^2 := Submodule.add_mem _ (Ideal.pow_mem_pow g.mid _)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g.right _))
    obtain ⟨Y,hY,hy⟩ := absorb hn g.swap ht hp
    refine ⟨_,_,_,hY.swap,?_⟩
    simp [Eqn,rep] at he hy ⊢
    linear_combination he + hy
  · refine arc B (fun t ↦ ⟨1,0,0,0,t^3⟩)
      ⟨const 1,const 0,const 0,const 0,param.pow _⟩ ?_ (by simp [rep])
    rintro t ht A _ ⟨x,y,z,g,he⟩
    refine ⟨_,_,_,(g.flip.swap.scale ((isUnit_iff_ne_zero.mpr ht).map (algebraMap ℂ A.carrier))).swap.flip,?_⟩
    simpa [Eqn,rep,mul_pow] using he
  refine arc B (fun t ↦ ⟨1,t^2,0,0,1⟩)
    ⟨const 1,param.pow _,const 0,const 0,const 1⟩ ?_ (by simp [rep])
  rintro t ht A hn ⟨x,y,z,g,he⟩
  obtain ⟨Z,hZ,hz⟩ := absorb hn g.flip.swap ht (Ideal.pow_mem_pow g.right 2)
  refine ⟨_,_,_,hZ.swap.flip,?_⟩
  simp [Eqn,rep] at he hz ⊢
  linear_combination he + hz

end FiniteHilbert.Eleven
