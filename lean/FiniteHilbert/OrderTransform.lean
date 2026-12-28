import FiniteHilbert.OrderProducts

/-! Transformation of a bracket monomial under a projective match.
The target can be the point at infinity. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

namespace Change

variable (M : Change u σ)

def target (a : ℂ) : Option ℂ := if M.bot a = 0 then none else some (M.move a)

def factor (a : ℂ) : ℂ :=
  if M.bot a = 0 then M.det / M.top a else M.det / M.bot a

theorem factor_ne (a : ℂ) : M.factor a ≠ 0 := by
  rw [factor]
  split
  · exact div_ne_zero M.det_ne (M.top_ne ‹_›)
  exact div_ne_zero M.det_ne ‹_›

theorem target_diff (a b : ℂ) (hb : M.bot b ≠ 0) :
    difference (M.target a) (M.move b) * M.bot b = M.factor a * σ (a-b) := by
  by_cases ha : M.bot a = 0
  · have ht := M.top_bot a b
    rw [ha,mul_zero,sub_zero] at ht
    rw [target,factor,if_pos ha,if_pos ha,div_mul_eq_mul_div,
      eq_div_iff (M.top_ne ha)]
    simpa [difference,mul_comm] using ht
  rw [target,factor,if_neg ha,if_neg ha,div_mul_eq_mul_div,eq_div_iff ha]
  change (M.move a - M.move b) * M.bot b * M.bot a = _
  rw [mul_assoc,mul_comm (M.bot b),M.move_diff ha hb]

theorem term_map (hv : v ∈ reorderings u) (b : Places q r → Fin d) (a : ℂ) :
    term ((M.move ∘ v) ∘ b) (M.target a) * (∏ i, M.bot (v (b i))) =
      (M.det^r * M.factor a^q) * σ (term (v ∘ b) (some a)) := by
  have hp := Finset.prod_congr (s₁ := Finset.univ) rfl (fun (i : Fin r) _ ↦
    M.diff_list hv (b (.inr (.inl i))) (b (.inr (.inr i))))
  have hh := Finset.prod_congr (s₁ := Finset.univ) rfl (fun (i : Fin q) _ ↦
    M.target_diff a _ (M.bot_list hv (b (.inl i))))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp hh
  have he := congrArg₂ (· * ·) hp hh
  rw [term,term,pairs,pairs,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Function.comp_apply,map_mul,map_prod,difference,Option.elim_some] at *
  convert he using 1 <;> ring

end Change

def multiplier (M : Change u σ) (h : Family L u B) (q r : ℕ) (a : ℂ) : ℂ :=
  (M.det^r * M.factor a^q)^size u / denominator M h

theorem multiplier_ne (M : Change u σ) (h : Family L u B) (q r : ℕ) (a : ℂ) :
    multiplier M h q r a ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ M.det_ne)
    (pow_ne_zero _ (M.factor_ne a)))) (denominator_ne M h)

theorem product_map (M : Change u σ) (O : Orbit L u) (h : Family L u B)
    (e : Layout B q r) (t : ↥O.keys) (a : ℂ) :
    product h e (σ ∘ t.val) (M.target a) =
      multiplier M h q r a * σ (product h e t.val (some a)) := by
  rw [multiplier,div_mul_eq_mul_div,eq_div_iff (denominator_ne M h),
    ← common_denominator O M h e t,product,product,
    ← M.image (O.occurs _ t.property),Finset.prod_image (fun _ hv _ hw ↦ M.move_inj hv hw),
    map_prod,← Finset.prod_mul_distrib]
  have he := Finset.prod_congr (s₁ := lists u t.val) rfl fun v hv ↦
    M.term_map (mem_lists.mp hv).1 (h.representative ∘ e) a
  rw [Finset.prod_mul_distrib (f := fun _ ↦ M.det^r * M.factor a^q),
    Finset.prod_const,O.size_eq] at he
  exact he

end FiniteHilbert.BinaryForms.Ordered
