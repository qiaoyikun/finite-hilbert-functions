import FiniteHilbert.CompressionMinors
import FiniteHilbert.RegularDensity
import FiniteHilbert.RootMultiplicityTable

/-! One separated compression forces a uniform bound on all geometric multiplicities. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision SymSq.Minors
variable {n k r m : ℕ} {A B : Projection n 2} {L M : Blocks ℂ}

open scoped ENat

theorem cut_bound (ha : SymSq.Fixed.Has A L) {D : Projection m 2} (hm : m ≤ n)
    (hd : RegularAway (rootsOf L) D) (h : Cut A D) (t : ℂ) :
    profile L t 1 ≤ n-m := by
  by_cases ht : t ∈ rootsOf L
  · obtain ⟨a,hl⟩ := ha
    obtain ⟨M,hr⟩ := Segre.record (op hd.1)
    have ho := (system_le_iff hd.1 a le_rfl hm).mp (h.inclusion m) t
    have he := (regularAway_iff (L := M) (A := D) ⟨hd.1,hr⟩ _).mp hd t ht
    rw [← coe_orderAt a t hm,← coe_orderAt hd.1 t le_rfl,ENat.coe_le_coe,
      order_total hd.1 hr,total_off he] at ho
    have hu := (profile_pair a hl t).upper hm 1
    omega
  rw [profile_off ht]
  exact Nat.zero_le _

end FiniteHilbert.Segre.Compression
