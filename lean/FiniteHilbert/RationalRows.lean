import HilbertModality.FiberCells
import HilbertModality.Chevalley

/-!
# Rational linear maps on complex tuples

We use rows of rational numbers so the same projection can later
be used over every subfield of the complex numbers.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Projection

variable {A B C : Type*} {S : Set A} {f : A → B} {g : B → C}

/-- A finite fibre condition restricted to a set. -/
def FiniteFibres (f : A → B) (S : Set A) := ∀ b, {a ∈ S | f a = b}.Finite

theorem FiniteFibres.comp (hg : FiniteFibres g (f '' S)) (hf : FiniteFibres f S) :
    FiniteFibres (g ∘ f) S := by
  intro c
  refine ((hg c).biUnion (t := fun b ↦ {a ∈ S | f a = b}) (fun b _ ↦ hf b)).subset ?_
  rintro a ⟨ha,he⟩
  exact Set.mem_biUnion ⟨⟨a,ha,rfl⟩,he⟩ ⟨ha,rfl⟩

theorem finiteFibres_injective (hi : Function.Injective f) (S : Set A) :
    FiniteFibres f S :=
  fun _ ↦ Set.Subsingleton.finite fun _ hx _ hy ↦ hi (hx.2.trans hy.2.symm)

variable {ι κ τ : Type} [Fintype ι]

/-- Apply a matrix with rational entries. -/
def values (P : κ → ι → ℚ) (x : ι → ℂ) (i : κ) : ℂ := ∑ j, (P i j : ℂ) * x j

theorem values_poly (P : κ → ι → ℚ) (i : κ) :
    PolyOn id (fun x ↦ values P x i) :=
  PolyOn.sum (fun j ↦ (PolyOn.const id (P i j : ℂ)).mul (PolyOn.coord id j))

theorem values_image [Fintype κ] (P : κ → ι → ℚ) {S : Set (ι → ℂ)}
    (hs : ConstructibleSet S) : ConstructibleSet (values P '' S) :=
  hs.image (values_poly P)

theorem dim_values [Fintype κ] (P : κ → ι → ℚ) (S : Set (ι → ℂ)) :
    affineDim (values P '' S) ≤ affineDim S :=
  affineDim_polynomial_image S (values_poly P)

theorem values_comp [Fintype κ] (Q : τ → κ → ℚ) (P : κ → ι → ℚ) :
    values (fun i j ↦ ∑ l, Q i l * P l j) = values Q ∘ values P := by
  funext x i
  simp only [values,Function.comp_apply,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem values_sub (P : κ → ι → ℚ) (x y : ι → ℂ) :
    values P (x-y) = values P x - values P y := by
  funext i
  simp only [Pi.sub_apply,values,mul_sub,Finset.sum_sub_distrib]

theorem values_smul (P : κ → ι → ℚ) (t : ℂ) (x : ι → ℂ) :
    values P (t • x) = t • values P x := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,values,Finset.mul_sum,mul_left_comm t]

open scoped Classical in
def pad (e : ι ↪ κ) (i : κ) (j : ι) : ℚ := if e j = i then 1 else 0

theorem values_pad (e : ι ↪ κ) (x : ι → ℂ) (j : ι) : values (pad e) x (e j) = x j := by
  classical
  simp [values,pad,e.injective.eq_iff,apply_ite,ite_mul]

theorem values_pad_injective (e : ι ↪ κ) :
    Function.Injective (values (pad e)) :=
  fun x y h ↦ funext fun i ↦ (values_pad e x i).symm.trans
    ((congrFun h (e i)).trans (values_pad e y i))


open scoped Classical in
/-- The projection forgetting one coordinate along the direction v. -/
def along (v : Option ι → ℚ) (i : ι) : Option ι → ℚ
  | none => -(v (some i) / v none)
  | some j => if j = i then 1 else 0

theorem values_along (v : Option ι → ℚ) (x : Option ι → ℂ) (i : ι) :
    values (along v) x i =
      x (some i) - (v (some i) : ℂ) / (v none : ℂ) * x none := by
  classical
  simp [values,Fintype.sum_option,along,apply_ite,ite_mul,sub_eq_add_neg,add_comm]

theorem finite_along {S : Set (Option ι → ℂ)} {v : Option ι → ℚ} (hv : v none ≠ 0)
    (h : ∀ x : Option ι → ℂ, {t : ℂ | (fun i ↦ (v i : ℂ) * t + x i) ∈ S}.Finite) :
    FiniteFibres (values (along v)) S := by
  intro y
  let z := fun i ↦ Option.elim i (0 : ℂ) y
  let f (t : ℂ) := fun i ↦ (v i : ℂ) * t + z i
  refine ((h z).image f).subset ?_
  rintro x ⟨hx,he⟩
  have hv' : (v none : ℂ) ≠ 0 := by exact_mod_cast hv
  have he' : f (x none / v none) = x := by
    funext i
    cases i with
    | none =>
      change (v none : ℂ) * (x none / v none) + 0 = _
      field_simp
    | some i =>
      change (v (some i) : ℂ) * (x none / v none) + y i = _
      rw [← he,values_along]
      ring
  exact ⟨_,show f _ ∈ S by rwa [he'],he'⟩

end FiniteHilbert.Projection
