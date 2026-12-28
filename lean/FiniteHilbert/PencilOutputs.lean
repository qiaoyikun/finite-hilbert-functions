import FiniteHilbert.PencilForms
import FiniteHilbert.PencilOrder
import FiniteHilbert.SmallDiagram

/-! Pencils of outputs as actual multiplication laws. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module FiniteHilbert.SymSq
namespace FiniteHilbert.Pencils

variable {P Q : Pair} {A B : Projection 3 2}

theorem law_curve {n q : ℕ} (A B : Projection n q) :
    PolynomialCurve (fun t ↦ law (A+t • B)) := by
  intro j
  obtain ⟨u, hu⟩ := Quad.law_poly n q j
  have he (i) : ∃ f : Polynomial ℂ, ∀ t : ℂ, entries (A+t • B) i = f.eval t := by
    refine ⟨Polynomial.C (entries A i) + Polynomial.X * Polynomial.C (entries B i), ?_⟩
    intro t
    simp [entries];exact mul_comm _ _
  obtain ⟨v, hv⟩ := eval_curve (fun t ↦ entries (A+t • B)) he u
  exact ⟨v, fun t ↦ (hu _).trans (hv t)⟩

theorem Outputs.full (h : Outputs A P) : Full P ↔ Function.Surjective A := by
  constructor
  · intro hp
    rw [← LinearMap.dualMap_injective_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have hh : f.comp two.symm.toLinearMap = 0 := by
      apply hp
      intro w
      rw [← h,LinearMap.comp_apply,LinearEquiv.coe_coe,two.symm_apply_apply]
      exact DFunLike.congr_fun hf _
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,two.symm_apply_apply,
      LinearMap.zero_apply] using DFunLike.congr_fun hh (two v)
  intro hs f hf
  have hh : f.comp (two.toLinearMap.comp A) = 0 := by
    apply squares_ext
    intro x
    obtain ⟨w,rfl⟩ := coords.symm.surjective x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,h w,hf,LinearMap.zero_apply]
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := two.surjective v
  obtain ⟨x,rfl⟩ := hs y
  exact DFunLike.congr_fun hh x

theorem output_normal (hs : Function.Surjective A) :
    ∃ i P, Outputs A P ∧ EquivPair P (shape i) := by
  let L := ((mul 3).compl₁₂ coords.symm.toLinearMap coords.symm.toLinearMap).compr₂
    (two.toLinearMap.comp A)
  let P := fun w ↦ L w w
  have h (x y) : L x y = L y x := by
    simp only [L,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,LinearEquiv.coe_coe,
      mul_symm (coords.symm x)]
  have hd : Done P :=
    pencil (L.compr₂ (LinearMap.fst ℂ ℂ ℂ)) (L.compr₂ (LinearMap.snd ℂ ℂ ℂ))
      (fun x y ↦ congrArg Prod.fst (h x y)) (fun x y ↦ congrArg Prod.snd (h x y))
  have hP : Outputs A P := fun _ ↦ rfl
  obtain ⟨i,hi⟩ := normal P hd (hP.full.mpr hs)
  exact ⟨i,P,hP,hi⟩

theorem Outputs.orbit (ha : Outputs A P) (hb : Outputs B Q) (h : EquivPair P Q)
    (hq : Full Q) : law B ∈ lawOrbit (law A) := by
  have hs := ha.full.mp (h.symm.full hq)
  obtain ⟨g,k,he⟩ := h
  let G := (coords.trans g).trans coords.symm
  have hh : two.toLinearMap.comp (A.comp (act G).toLinearMap) =
      k.toLinearMap.comp (two.toLinearMap.comp B) := by
    apply squares_ext
    intro x
    obtain ⟨v,rfl⟩ := coords.symm.surjective x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,act_mul,G,LinearEquiv.trans_apply,
      coords.apply_symm_apply,ha (g v),hb v,he]
  apply lawOrbit_symm
  apply orbit_of_ker (hb.full.mp hq) hs G
  intro z
  have hz : two (A (act G z)) = k (two (B z)) := DFunLike.congr_fun hh z
  rw [← two.map_eq_zero_iff (x := A _), hz,k.map_eq_zero_iff,two.map_eq_zero_iff]

theorem Outputs.step {i j : Fin 8} (ha : Outputs A (shape i)) (hb : Outputs B (shape j))
    (h : j ∈ Fixed.pencils.children i) : Degenerates (law A) (law B) := by
  obtain ⟨b,p,q,hpq⟩ := Pencils.step i j h
  let m := basis 3 s(p,q)
  let u := if b then m else 0
  let v := if b then 0 else m
  let R := fun w ↦ (quad 3 u (coords.symm w),quad 3 v (coords.symm w))
  have hr : Forms u v R := fun _ ↦ rfl
  obtain ⟨C,hc⟩ := hr.toOutputs
  apply degenerates_of_curve (law_curve B C) _ (by simp)
  intro t ht
  apply lawOrbit_symm
  refine Outputs.orbit ?_ ha (hpq t ht) (shape_full i)
  intro w
  rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hb,hc]
  cases b <;> ext <;> simp [R,u,v,m,quad_basis,path,Prod.smul_mk]

open Quad in
def outputFamily (z : Law 5) (w : V) : W :=
  let x := left 3 2 (coords.symm w)
  two (back 3 2 (z x x))

theorem outputFamily_poly : PolyFamily outputFamily := by
  intro w
  let L : Law 5 →ₗ[ℂ] W :=
    { toFun z := outputFamily z w
      map_add' := by intros; simp [outputFamily]
      map_smul' := by intros; simp [outputFamily] }
  exact ⟨law_linear ((LinearMap.fst _ _ _).comp L),
    law_linear ((LinearMap.snd _ _ _).comp L)⟩

open Quad in
theorem Outputs.weak (ha : Outputs A P) {z} (hz : z ∈ lawOrbit (SymSq.law A)) :
    Weak P (outputFamily z) := by
  obtain ⟨g,hg⟩ := hz
  let G := (front 3 2).comp (g.symm.toLinearMap.comp (left 3 2))
  let K := (back 3 2).comp (g.toLinearMap.comp (right 3 2))
  refine ⟨coords.toLinearMap.comp (G.comp coords.symm.toLinearMap),
    two.toLinearMap.comp (K.comp two.symm.toLinearMap), ?_⟩
  intro w
  have he (x) : z x x = g (SymSq.law A (g.symm x) (g.symm x)) := by simp only [hg,
    LinearEquiv.apply_symm_apply]
  simp only [outputFamily,he,SymSq.law_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [← ha,coords.symm_apply_apply,two.symm_apply_apply]
  rfl

theorem Outputs.approaches (ha : Outputs A P) (hb : Outputs B Q)
    (h : Degenerates (law A) (law B)) : Approaches P Q := by
  intro p hp hz
  have he : outputFamily (law B) = Q := by
    funext w
    dsimp only [outputFamily]
    rw [law_apply B,Quad.front_left,Quad.back_right,hb w]
  rw [← he]
  exact h.zero (hp.poly outputFamily_poly) fun _ h' ↦ hz _ (ha.weak h')

theorem output_models (i : Fin 8) :
    ∃ A : Projection 3 2, Function.Surjective A ∧ Outputs A (shape i) := by
  obtain ⟨u,v,h⟩ := forms_shape i
  obtain ⟨A,ha⟩ := h.toOutputs
  exact ⟨A,ha.full.mp (shape_full i),ha⟩

def outputDiagram : Fixed.pencils.Vertex ≃o Classes [1,3,2] := by
  let A := fun i ↦ (output_models i).choose
  have ha (i) : Function.Surjective (A i) := (output_models i).choose_spec.1
  have h (i) : Outputs (A i) (shape i) := (output_models i).choose_spec.2
  apply Fixed.pencils.diagram (H := [1,3,2]) (fun i ↦ law (A i))
  · exact fun i ↦ mem (by decide) (by decide) (ha i)
  · intro z hz
    obtain ⟨B,hB,hz⟩ := exists_projection (n := 3) (q := 2) hz
    obtain ⟨i,P,hP,he⟩ := output_normal hB
    exact ⟨i,lawOrbit_trans (lawOrbit_symm (hP.orbit (h i) he (shape_full i))) hz⟩
  · exact fun i j ↦ (h i).step (h j)
  exact fun i j hd ↦ necessary i j ((h i).approaches (h j) hd)

theorem output_witness (i : Fin 8) :
    ∃ A : Projection 3 2, Function.Surjective A ∧ Outputs A (shape i) ∧
      law A ∈ orbit (outputDiagram (Fixed.pencils.enum i)) := by
  obtain ⟨ha,h⟩ := (output_models i).choose_spec
  refine ⟨_,ha,h,?_⟩
  exact (eq_ofLaw_iff _ (⟨_,mem (by decide) (by decide) ha⟩ : Locus [1,3,2])).mp rfl

end FiniteHilbert.Pencils
