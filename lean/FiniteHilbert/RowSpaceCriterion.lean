import FiniteHilbert.RowReduction
import FiniteHilbert.MinorRemainder

/-! A determinantal span on a fixed frame is complete in its degree. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable {v : Fin k → Fin n → K} {d : Fin k → Cov K n}

theorem row_dvd {p q : K[X]} (hp : ∀ l, p ∣ operatorMinor T v l)
    (hq : q ∈ rowSpace T v) : p ∣ q := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨l,rfl⟩ := hq
    exact hp l
  | zero => exact dvd_zero _
  | add _ _ _ _ ha hb => exact dvd_add ha hb
  | smul c x _ hx => rw [← C_mul']; exact dvd_mul_of_dvd_right hx _

theorem row_stable (hd : DualFrame v d) (h : StableRows T v) {p : K[X]}
    (hp : p.natDegree ≤ k) (hc : ∀ q : K[X], (∀ l, q ∣ operatorMinor T v l) → q ∣ p) :
    p ∈ rowSpace T v := by
  have ha : operatorMinor T v d ∣ p :=
    hc _ fun l ↦ ⟨_,h.factor hd l⟩
  obtain ⟨c,rfl⟩ := quotient_constant ha (by rwa [hd.degree])
  exact Submodule.smul_mem _ _ (row_mem _ _ _)

theorem row_iff (hd : DualFrame v d) (p : K[X]) :
    p ∈ rowSpace T v ↔ p.natDegree ≤ k ∧
      ∀ q : K[X], (∀ l, q ∣ operatorMinor T v l) → q ∣ p := by
  refine ⟨fun h ↦ ⟨row_degree h,fun _ hh ↦ row_dvd hh h⟩,?_⟩
  rintro ⟨hp,hc⟩
  induction k generalizing p with
  | zero => exact row_stable hd (fun _ _ i ↦ Fin.elim0 i) hp hc
  | succ k ih =>
    by_cases h : StableRows T v
    · exact row_stable hd h hp hc
    obtain ⟨u,f,hf,hu,hq⟩ := reduce_rows hd h
    apply (Submodule.sub_mem_iff_left _ ((rowSpace T v).smul_mem (p.coeff (k+1))
      (row_mem T v d))).mp
    apply hu
    apply ih hf
    · exact drop_degree hp (operator_degree ..) (hd.top T)
    intro q hh
    rw [← C_mul']
    exact dvd_sub (hc q (hq q hh)) (dvd_mul_of_dvd_right (hq q hh d) _)

end FiniteHilbert.PencilIndex
