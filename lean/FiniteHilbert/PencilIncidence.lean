import FiniteHilbert.PencilTests

/-!
# Two incidence tests for pencils

Three discriminants on fixed planes give a 3 × 3 coefficient matrix.
If some member of the pencil is a square, the matrix kills an element
of the Veronese conic. A common factor is tested by a binary resultant.
-/

noncomputable section
open HilbertModality HilbertModality.Conics Matrix
namespace FiniteHilbert.Pencils

def polar₁ (x y : V) (P : Pair) := (P (x+y)).1-(P x).1-(P y).1
def polar₂ (x y : V) (P : Pair) := (P (x+y)).2-(P x).2-(P y).2

theorem pol₁ (x y : V) : Test (polar₁ x y) :=
  ((Test.fst (x+y)).sub (Test.fst x)).sub (Test.fst y)
theorem pol₂ (x y : V) : Test (polar₂ x y) :=
  ((Test.snd (x+y)).sub (Test.snd x)).sub (Test.snd y)

def minor (x y : V) (P : Pair) : Vec 3 :=
  ![4*(P x).1*(P y).1 - (polar₁ x y P)^2,
    4*((P x).1*(P y).2+(P x).2*(P y).1)-2*polar₁ x y P*polar₂ x y P,
    4*(P x).2*(P y).2 - (polar₂ x y P)^2]

theorem minor_poly (x y : V) (i : Fin 3) : Test (fun P ↦ minor x y P i) := by
  fin_cases i
  · exact (((Test.const 4).mul (Test.fst x)).mul (Test.fst y)).sub ((pol₁ x y).pow 2)
  · exact ((Test.const 4).mul (((Test.fst x).mul (Test.snd y)).add
      ((Test.snd x).mul (Test.fst y)))).sub (((Test.const 2).mul (pol₁ x y)).mul (pol₂ x y))
  exact (((Test.const 4).mul (Test.snd x)).mul (Test.snd y)).sub ((pol₂ x y).pow 2)

def planes : Fin 3 → V × V := ![(X,Y),(X,Z),(X+Y,X+Z)]

def minors (P : Pair) := Matrix.of fun i ↦ minor (planes i).1 (planes i).2 P

def squareTest (P : Pair) := (minors P).det

theorem square_poly : Test squareTest := by
  constructor
  intro m F h
  exact PolyOn.det (M := fun z ↦ minors (F z))
    fun i j ↦ (minor_poly (planes i).1 (planes i).2 j).poly h

theorem eval_minor (P : Pair) (x y : V) (a b : ℂ) :
    minor x y P ⬝ᵥ ![a^2,a*b,b^2] =
      4*form a b x P*form a b y P - (polar a b x y P)^2 := by
  simp [dotProduct,Fin.sum_univ_three,minor,polar,form,polar₁,polar₂]
  ring

theorem square_vanish (P : Pair) {a b c : ℂ} (hn : a ≠ 0 ∨ b ≠ 0) (l : V →ₗ[ℂ] ℂ)
    (h : ∀ x, form a b x P = c*(l x)^2) : squareTest P = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨![a^2,a*b,b^2],?_,?_⟩
  · intro he
    rcases hn with ha|hb
    · exact pow_ne_zero 2 ha (congrFun he 0)
    exact pow_ne_zero 2 hb (congrFun he 2)
  funext i
  change minor (planes i).1 (planes i).2 P ⬝ᵥ ![a^2,a*b,b^2] = 0
  rw [eval_minor,polar,h,h,h,map_add]
  ring

theorem orthogonal (x y : ℂ) : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a*x+b*y = 0 := by
  by_cases h : x = 0 ∧ y = 0
  · exact ⟨1,0,.inl one_ne_zero,by simp [h.1]⟩
  exact ⟨-y,x,by simp; tauto,by ring⟩

theorem weak_square {P R : Pair} (l : V →ₗ[ℂ] ℂ)
    (hs : (∀ v, (P v).1 = l v ^ 2) ∨ (∀ v, (P v).2 = l v ^ 2))
    (h : Weak P R) : squareTest R = 0 := by
  obtain ⟨g,k,h⟩ := h
  rcases hs with hx|hx
  · obtain ⟨a,b,hn,he⟩ := orthogonal (k (0,1)).1 (k (0,1)).2
    refine square_vanish R (c := a*(k (1,0)).1+b*(k (1,0)).2) hn (l.comp g) ?_
    intro v
    rw [form,h,out,hx,LinearMap.comp_apply]
    linear_combination (P (g v)).2*he
  obtain ⟨a,b,hn,he⟩ := orthogonal (k (1,0)).1 (k (1,0)).2
  refine square_vanish R (c := a*(k (0,1)).1+b*(k (0,1)).2) hn (l.comp g) ?_
  intro v
  rw [form,h,out,hx,LinearMap.comp_apply]
  linear_combination (P (g v)).1*he

theorem square_test : Separates squareTest [2,4,6,7] [0,1,3,5] := by
  refine ⟨square_poly,?_,?_⟩
  · intro i hi R h
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact weak_square ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ W))
        (.inr fun _ ↦ rfl) h
    all_goals exact weak_square (LinearMap.fst ℂ ℂ W) (.inl fun _ ↦ rfl) h
  intro j hj
  have hp : planes 2 = (X+Y,X+Z) := rfl
  have hm (P x y) : minor x y P 2 = 4*(P x).2*(P y).2-(polar₂ x y P)^2 := rfl
  simp at hj
  rcases hj with rfl|rfl|rfl|rfl <;>
    simp only [squareTest,Matrix.det_fin_three,minors,Matrix.of_apply,hp,hm] <;>
    norm_num [planes,minor,X,Y,Z,polar₁,polar₂,shape]

def resultant (P : Pair) :=
  ((P X).1*(P Y).2-(P X).2*(P Y).1)^2 -
    ((P X).1*polar₂ X Y P-(P X).2*polar₁ X Y P)*
      (polar₁ X Y P*(P Y).2-polar₂ X Y P*(P Y).1)

theorem resultant_poly : Test resultant :=
  ((((Test.fst X).mul (Test.snd Y)).sub ((Test.snd X).mul (Test.fst Y))).pow 2).sub
    ((((Test.fst X).mul (pol₂ X Y)).sub ((Test.snd X).mul (pol₁ X Y))).mul
      (((pol₁ X Y).mul (Test.snd Y)).sub ((pol₂ X Y).mul (Test.fst Y))))

theorem common_factor {P R : Pair} (f : V →ₗ[ℂ] W) (hp : ∀ x, P x = x.1 • f x)
    (h : Weak P R) : resultant R = 0 := by
  obtain ⟨g,k,h⟩ := h
  have he (x) : R x = (g x).1 • k (f (g x)) := by rw [h,hp,map_smul]
  have hf (a : ℂ) (w : W) : (a • w).1 = a*w.1 := rfl
  have hs (a : ℂ) (w : W) : (a • w).2 = a*w.2 := rfl
  simp only [resultant,polar₁,polar₂,he,map_add,hf,hs,Prod.fst_add,
    Prod.snd_add,smul_eq_mul]
  ring

theorem factor_test : Separates resultant [5,7] [6] := by
  refine ⟨resultant_poly,?_,?_⟩
  · intro i hi R h
    simp at hi
    rcases hi with rfl|rfl
    · exact common_factor (LinearMap.snd ℂ ℂ W) (fun _ ↦ rfl) h
    refine common_factor ((LinearMap.fst ℂ ℂ W).prod
      ((LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ W))) ?_ h
    rintro ⟨x,y,z⟩
    simp [shape,pow_two]
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  norm_num [resultant,X,Y,polar₁,polar₂,shape]

end FiniteHilbert.Pencils
