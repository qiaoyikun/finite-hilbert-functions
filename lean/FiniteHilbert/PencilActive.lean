import FiniteHilbert.PencilOutputs
import FiniteHilbert.AdjoinImage

/-! Recovering the common radical by testing translations of a pair of quadrics. -/
noncomputable section
open HilbertModality HilbertModality.Conics Module FiniteHilbert.SymSq
namespace FiniteHilbert.Pencils

def active (i : Fin 8) := activeDim (outputDiagram (Fixed.pencils.enum i))

theorem active_bounds (i : Fin 8) : 2 ≤ active i ∧ active i ≤ 3 := by
  refine ⟨?_,active_le _⟩
  by_contra! hn
  obtain ⟨a,_⟩ := (adjoin_range (n := 1) (q := 2) (m := 3)
    (by decide) (by decide) (by decide) (outputDiagram (Fixed.pencils.enum i))).mpr
      (Nat.le_of_lt_succ hn)
  obtain ⟨A,hA⟩ := projection_in_orbit a
  have he := ker_dim (surj_of_orbit hA)
  rw [show monomialCount 1 2 = 1 by decide] at he
  omega

theorem translation {A : Projection 3 2} {P : Pair} (h : Outputs A P) (x : Vec 3) :
    tensor A x = 0 ↔ ∀ v : V, P (coords x + v) = P v := by
  have he (y : Vec 3) : P (coords y) = two (tensor A y y) := by
    rw [← h,LinearEquiv.symm_apply_apply]
    rfl
  have hh (y : Vec 3) : P (coords x + coords y) = P (coords y) ↔
      tensor A x x + tensor A x y + (tensor A x y + tensor A y y) = tensor A y y := by
    rw [← map_add,he,he,two.injective.eq_iff,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      tensor_symm A y x]
  constructor
  · intro hz v
    obtain ⟨y,rfl⟩ := coords.surjective v
    exact (hh y).mpr (by simp [hz])
  intro ht
  have hx : tensor A x x = 0 := by simpa using (hh 0).mp (ht _)
  apply LinearMap.ext
  intro y
  have hu := (hh y).mp (ht _)
  rw [hx,zero_add,← add_assoc,add_eq_right] at hu
  funext i
  exact add_self_eq_zero.mp (congrFun hu i)

theorem active_iff (i : Fin 8) :
    active i = 3 ↔ ∀ w : V, (∀ v, shape i (w + v) = shape i v) → w = 0 := by
  obtain ⟨A,_,hA,ha⟩ := output_witness i
  rw [active,active_full ha,injective_iff_map_eq_zero]
  constructor
  · intro h w hw
    obtain ⟨x,rfl⟩ := coords.surjective w
    rw [h x ((translation hA x).mpr hw),map_zero]
  intro h x hx
  exact coords.map_eq_zero_iff.mp (h _ ((translation hA x).mp hx))

theorem active_four : active 4 = 3 := by
  rw [active_iff]
  rintro ⟨x,y,z⟩ h
  have h₀ := h (0,0,0)
  have h₁ := h (1,0,0)
  simp [Prod.mk_add_mk,shape] at h₀ h₁
  simp [Prod.mk_zero_zero,h₀.1] at *
  simp_all

theorem active_five : active 5 = 3 := by
  rw [active_iff]
  rintro ⟨x,y,z⟩ h
  have h₀ := h (0,0,0)
  have h₁ := h (1,0,0)
  have h₂ := h (0,1,0)
  simp only [Prod.mk_add_mk,shape,Prod.mk.injEq,zero_add,add_zero] at h₀ h₁ h₂
  change (x,y,z) = (0,0,0)
  exact Prod.ext (by linear_combination h₂.1 - h₀.1)
    (Prod.ext (by linear_combination h₁.1 - h₀.1) (by linear_combination h₁.2 - h₀.2))

theorem active_six : active 6 = 2 := by
  have hn : active 6 ≠ 3 := by
    rw [ne_eq,active_iff]
    intro h
    have hz := h (0,0,1) (by rintro ⟨x,y,z⟩; simp [shape])
    simp at hz
  have := active_bounds 6
  omega

theorem active_eq (i : Fin 8) : active i = if i < 6 then 3 else 2 := by
  have hle (j k : Fin 8) (h : j = k ∨ j ∈ Fixed.pencils.below k) :
      active j ≤ active k :=
    active_mono (outputDiagram.monotone (show Fixed.pencils.enum j ≤ Fixed.pencils.enum k from h))
  have h := active_bounds i
  split
  next hi =>
    by_cases he : i = 5
    · subst i
      exact active_five
    have hl : i < 5 := by omega
    have := hle 4 i ((by decide : ∀ j : Fin 8, j < 5 → 4 = j ∨ 4 ∈ Fixed.pencils.below j) i hl)
    rw [active_four] at this
    omega
  next hi =>
    have := hle i 6 ((by decide : ∀ j : Fin 8, ¬j < 6 → j = 6 ∨ j ∈ Fixed.pencils.below 6) i hi)
    rw [active_six] at this
    omega

end FiniteHilbert.Pencils
