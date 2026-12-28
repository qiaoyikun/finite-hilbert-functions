import FiniteHilbert.LongScalarProfile

/-!
# Choosing the tangent direction and the transverse generator
-/

noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable {A : LocalModel} {x y X Y : A.carrier} {s t : Coeff}

/-- Index j records the coefficient of the row with y-exponent j+2. -/
def rows (t : Coeff) (q : ℕ) : ℂ := if q < 2 then 0 else t (q-2)

@[simp] theorem rows_one (t : Coeff) : rows t 1 = 0 := rfl
@[simp] theorem rows_add (t : Coeff) (q) : rows t (q+2) = t q := by simp [rows]

structure Adapted (A : LocalModel) (x y : A.carrier) (d e : ℕ) : Prop where
  gen : Gen A x y
  chain : Chain A x d e
  cross : x^(d-1)*y = 0

theorem rank_d (he : d ≤ e) (ha : HasHilbert A (hilbert d e)) :
    layerRank A d = 1 := (ha.2.2.2 d).trans (coeff_after le_rfl he)

theorem ends (he : d ≤ e) (ha : HasHilbert A (hilbert d e)) :
    maximal A ^ e ≠ ⊥ ∧ maximal A ^ (e+1) = ⊥ := by
  simpa only [lastDegree_eq he] using And.intro ha.2.1 ha.2.2.1

theorem adapt (hd : 2 ≤ d) (he : d ≤ e) (ha : HasHilbert A (hilbert d e)) :
    ∃ x y, Adapted A x y d e := by
  obtain ⟨x,y,g⟩ := generators_two ha (embDim_eq hd)
  obtain ⟨hm,hn⟩ := ends he ha
  have hr := rank_d he ha
  have hp : 1 ≤ d := by omega
  obtain ⟨x,y,g,_,hx⟩ := Binary.Lifting.select (n := d-1) g hm hn (by
    rw [Nat.sub_add_cancel hp,hr]; exact hp)
  have h := chain_of_power hp he hr hm hn g.left (lower_nonzero g.left hx hn he)
  have hw : x^(d-1)*y ∈ maximal A ^ (d-1) * maximal A :=
    Ideal.mul_mem_mul (Ideal.pow_mem_pow g.left _) g.right
  rw [← pow_succ,Nat.sub_add_cancel hp,h.powers d le_rfl,Ideal.mem_span_singleton] at hw
  obtain ⟨c,hc⟩ := hw
  refine ⟨x,_,g.shear c,h,?_⟩
  rw [mul_sub,hc,mul_comm c x,← mul_assoc,← pow_succ,Nat.sub_add_cancel hp,sub_self]

theorem Adapted.trans (h : Adapted A x y d e) : y ∈ transverse A x d :=
  mem_transverse.mpr ⟨h.gen.right,h.cross⟩

theorem Adapted.present (h : Adapted A x y d e) :
    ∃ t, Presented A x y e d (rows t) := by
  have hw (i : ℕ) : ∃ c : ℂ, ∀ p, p+(i+2) = d → x^p * y^(i+2) = c • x^e := by
    by_cases hi : i+2 ≤ d
    · let p := d-(i+2)
      have hv : x^p*y^(i+1) ∈ maximal A ^ (d-1) := by
        rw [show d-1 = p+(i+1) by dsimp [p]; omega,pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left _) (Ideal.pow_mem_pow h.gen.right _)
      obtain ⟨c,hc⟩ := h.chain.last_line (h.chain.mixed h.trans hv)
      refine ⟨c,fun q hq ↦ ?_⟩
      rw [show q = p by dsimp [p]; omega,pow_succ y (i+1),← mul_assoc,mul_comm _ y,hc]
    exact ⟨0,fun p h ↦ by omega⟩
  choose t ht using hw
  refine ⟨t,h.gen,h.chain.cutoff,fun p q hq hp ↦ ?_⟩
  match q with
  | 0 => omega
  | 1 => rw [show p = d-1 by omega,pow_one,h.cross,rows_one,zero_smul]
  | i+2 => rw [rows_add,ht i p hp]

end FiniteHilbert.LongScalar
