import FiniteHilbert.SegreAlgebras

/-! Coordinate formulas for the five possible lengths of the Jordan chains. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

def Template (L : Blocks ℂ) (J : Vec 4 → Vec 4) :=
  ∀ T : End ℂ (Vec 4), (∀ x, T x = J x) → Records T L

def chain4 (a : ℂ) (x : Vec 4) : Vec 4 :=
  ![x 1+a*x 0,x 2+a*x 1,x 3+a*x 2,a*x 3]

def chain31 (a b : ℂ) (x : Vec 4) : Vec 4 :=
  ![x 1+a*x 0,x 2+a*x 1,a*x 2,b*x 3]

def chain22 (a b : ℂ) (x : Vec 4) : Vec 4 :=
  ![x 1+a*x 0,a*x 1,x 3+b*x 2,b*x 3]

def chain211 (a b c : ℂ) (x : Vec 4) : Vec 4 :=
  ![x 1+a*x 0,a*x 1,b*x 2,c*x 3]

def chain1111 (a b c d : ℂ) (x : Vec 4) : Vec 4 :=
  ![a*x 0,b*x 1,c*x 2,d*x 3]

theorem chains4 (a : ℂ) : Template [(a,4)] (chain4 a) := by
  intro T h
  refine (jordan_record a (show 0 < 4 by decide)).transfer
    ⟨LinearEquiv.refl ℂ _,fun x ↦ ?_⟩
  rw [h]
  have hz : (0 : ℂ)+a*x 3 = a*x 3 := zero_add _
  funext i
  fin_cases i
  exacts [rfl,rfl,rfl,hz]

theorem chains31 (a b : ℂ) : Template [(a,3),(b,1)] (chain31 a b) := by
  intro T h
  let e : (Vec 3 × Vec 1) ≃ₗ[ℂ] Vec 4 :=
    { toFun x := ![x.1 0,x.1 1,x.1 2,x.2 0]
      invFun x := (![x 0,x 1,x 2],![x 3])
      left_inv x := by
        apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
      right_inv x := by funext i; fin_cases i <;> rfl
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }
  refine ((jordan_record a (show 0 < 3 by decide)).prod
    (jordan_record b (show 0 < 1 by decide))).transfer ⟨e,fun x ↦ ?_⟩
  rw [h]
  change ![x.1 1+a*x.1 0,x.1 2+a*x.1 1,0+a*x.1 2,0+b*x.2 0] =
    ![x.1 1+a*x.1 0,x.1 2+a*x.1 1,a*x.1 2,b*x.2 0]
  simp

theorem chains22 (a b : ℂ) :
    Template [(a,2),(b,2)] (chain22 a b) := by
  intro T h
  let e : (Vec 2 × Vec 2) ≃ₗ[ℂ] Vec 4 :=
    { toFun x := ![x.1 0,x.1 1,x.2 0,x.2 1]
      invFun x := (![x 0,x 1],![x 2,x 3])
      left_inv x := by
        repeat' apply Prod.ext
        all_goals funext i; fin_cases i <;> rfl
      right_inv x := by funext i; fin_cases i <;> rfl
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }
  refine ((jordan_record a (show 0 < 2 by decide)).prod
    (jordan_record b (show 0 < 2 by decide))).transfer ⟨e,fun x ↦ ?_⟩
  rw [h]
  change ![x.1 1+a*x.1 0,0+a*x.1 1,x.2 1+b*x.2 0,0+b*x.2 1] =
    ![x.1 1+a*x.1 0,a*x.1 1,x.2 1+b*x.2 0,b*x.2 1]
  simp

theorem chains211 (a b c : ℂ) :
    Template [(a,2),(b,1),(c,1)] (chain211 a b c) := by
  intro T h
  let e : (Vec 2 × Vec 1 × Vec 1) ≃ₗ[ℂ] Vec 4 :=
    { toFun x := ![x.1 0,x.1 1,x.2.1 0,x.2.2 0]
      invFun x := (![x 0,x 1],![x 2],![x 3])
      left_inv x := by
        repeat' apply Prod.ext
        all_goals funext i; fin_cases i <;> rfl
      right_inv x := by funext i; fin_cases i <;> rfl
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }
  refine ((jordan_record a (show 0 < 2 by decide)).prod
    ((jordan_record b (show 0 < 1 by decide)).prod
    (jordan_record c (show 0 < 1 by decide)))).transfer ⟨e,fun x ↦ ?_⟩
  rw [h]
  change ![x.1 1+a*x.1 0,0+a*x.1 1,0+b*x.2.1 0,0+c*x.2.2 0] =
    ![x.1 1+a*x.1 0,a*x.1 1,b*x.2.1 0,c*x.2.2 0]
  simp

theorem chains1111 (a b c d : ℂ) :
    Template [(a,1),(b,1),(c,1),(d,1)] (chain1111 a b c d) := by
  intro T h
  let e : (Vec 1 × Vec 1 × Vec 1 × Vec 1) ≃ₗ[ℂ] Vec 4 :=
    { toFun x := ![x.1 0,x.2.1 0,x.2.2.1 0,x.2.2.2 0]
      invFun x := (![x 0],![x 1],![x 2],![x 3])
      left_inv x := by
        repeat' apply Prod.ext
        all_goals funext i; fin_cases i; rfl
      right_inv x := by funext i; fin_cases i <;> rfl
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }
  refine ((jordan_record a (show 0 < 1 by decide)).prod
    ((jordan_record b (show 0 < 1 by decide)).prod
    ((jordan_record c (show 0 < 1 by decide)).prod
    (jordan_record d (show 0 < 1 by decide))))).transfer ⟨e,fun x ↦ ?_⟩
  rw [h]
  change ![0+a*x.1 0,0+b*x.2.1 0,0+c*x.2.2.1 0,0+d*x.2.2.2 0] =
    ![a*x.1 0,b*x.2.1 0,c*x.2.2.1 0,d*x.2.2.2 0]
  simp

end FiniteHilbert.Segre.Four
