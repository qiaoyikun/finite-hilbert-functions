import FiniteHilbert.SegreAlgebras

/-! Two-dimensional pieces for both merging distinct roots and splitting a block. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

def piece (a b c : ℂ) : End ℂ (Vec 2) where
  toFun x := ![a*x 0+c*x 1,b*x 0+a*x 1]
  map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring

theorem piece_apply (a b c : ℂ) (x : Vec 2) :
    piece a b c x = ![a*x 0+c*x 1,b*x 0+a*x 1] := rfl

theorem piece_scalar (a : ℂ) : Records (piece a 0 0) [(a,1),(a,1)] := by
  let e : (Vec 1 × Vec 1) ≃ₗ[ℂ] Vec 2 :=
    { toFun x := ![x.1 0,x.2 0]
      invFun x := (![x 0],![x 1])
      left_inv x := by
        apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
      right_inv x := by funext i; fin_cases i <;> rfl
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }
  have h := jordan_record a (show 0 < 1 by decide)
  refine (h.prod h).transfer ⟨e,fun x ↦ ?_⟩
  change ![0+a*x.1 0,0+a*x.2 0] = piece a 0 0 ![x.1 0,x.2 0]
  simp [piece_apply]

theorem piece_block (a : ℂ) {c : ℂ} (hc : c ≠ 0) : Records (piece a 0 c) [(a,2)] := by
  let e : Vec 2 ≃ₗ[ℂ] Vec 2 :=
    { toFun x := ![c*x 0,x 1]
      invFun x := ![x 0/c,x 1]
      left_inv x := by funext i; fin_cases i <;> simp [hc]
      right_inv x := by funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hc]
      map_add' := by intros; funext i; fin_cases i <;> simp [mul_add]
      map_smul' := by intros; funext i; fin_cases i <;> simp; ring }
  refine (jordan_record a (show 0 < 2 by decide)).transfer ⟨e,fun x ↦ ?_⟩
  change ![c*(x 1+a*x 0),0+a*x 1] = piece a 0 c ![c*x 0,x 1]
  funext i
  fin_cases i <;> simp [piece_apply]
  ring

theorem piece_roots (a : ℂ) {t : ℂ} (ht : t ≠ 0) :
    Records (piece a (t^2) 1) [(a-t,1),(a+t,1)] := by
  let e : (Vec 1 × Vec 1) ≃ₗ[ℂ] Vec 2 :=
    { toFun x := ![x.1 0+x.2 0,t*(x.2 0-x.1 0)]
      invFun x := (![(x 0-x 1/t)/2],![(x 0+x 1/t)/2])
      left_inv x := by
        apply Prod.ext <;> funext i <;> fin_cases i <;> simp [ht] <;> ring
      right_inv x := by funext i; fin_cases i <;> simp <;> field_simp <;> ring
      map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
      map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring }
  refine ((jordan_record (a-t) (show 0 < 1 by decide)).prod
    (jordan_record (a+t) (show 0 < 1 by decide))).transfer ⟨e,fun x ↦ ?_⟩
  change ![(0+(a-t)*x.1 0)+(0+(a+t)*x.2 0),t*((0+(a+t)*x.2 0)-(0+(a-t)*x.1 0))] =
    piece a (t^2) 1 ![x.1 0+x.2 0,t*(x.2 0-x.1 0)]
  funext i
  fin_cases i <;> simp [piece_apply] <;> ring

end FiniteHilbert.Segre.Four
