import FiniteHilbert.TracePolynomial
import FiniteHilbert.MarkedPacket

/-! The normalized degree records the multiplicity of the chosen point. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

theorem centered_top {a : ℕ → K} (hn : a n ≠ 0) : centeredCoeff n a 0 = 1 := by
  rw [centeredCoeff,Nat.sub_zero,shifted,Finset.sum_eq_single n]
  · simp [div_self hn]
  · intro i hi hne
    have hl := Finset.mem_range.mp hi
    simp [Nat.choose_eq_zero_of_lt (by omega : i < n)]
  simp

theorem signal_top (hm : m ≤ mult u i) :
    (signal u i).coeff (d-m) = if mult u i = m then 1 else 0 := by
  let p := Marked.polynomial u (u i)
  have hr : Reads (RingHom.id ℂ) d p.coeff p := ⟨Marked.bound _ _,fun _ _ ↦ rfl⟩
  have ht : p.natDegree + mult u i = d := Marked.degree u i
  change (Dense.expand (RingHom.id ℂ) d (canonical d p.coeff)).coeff (d-m) = _
  rw [expand_coeff,if_pos (Nat.sub_le _ _),RingHom.id_apply,canonical_spec,hr.last_eq]
  by_cases he : mult u i = m
  · have hn : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (Marked.nonzero _ _)
    rw [if_pos he,show d-m = p.natDegree by omega,if_pos le_rfl,Nat.sub_self]
    simp [Weights.coordinate,centered_top hn]
  rw [if_neg he,if_neg (by omega : ¬ d-m ≤ p.natDegree)]

theorem test_mark (ht : Separates u t) (hm : m < mult u i) :
    (numeratorPoly (packet u t) (d-m)).eval (sample u t i) = 0 ↔ m+1 < mult u i := by
  have hd := mult_le u i
  have eq : d-m = d-(m+1)+1 := by omega
  obtain ⟨hne,he⟩ := packet_column ht i (Nat.sub_le d m)
  rw [numerator_eval,(div_eq_iff hne).mp he,eq,weight]
  change (signal u i).coeff (d-(m+1)) * _ = 0 ↔ _
  rw [signal_top (m := m+1) hm]
  split <;> simp [hne] <;> omega

end FiniteHilbert.Moments
