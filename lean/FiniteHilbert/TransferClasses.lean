import FiniteHilbert.TransferDeformation
import FiniteHilbert.OptionalBlock

/-! The algebra degeneration survives any fixed complementary block list. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {n p q : ℕ} {x y : Classes [1,n,2]} {a : ℂ} {L M R : Blocks ℂ}

def withPair {K : Type*} (a : K) (p q : ℕ) (R : Blocks K) : Blocks K :=
  (singleBlock a p ++ singleBlock a q) ++ R

theorem perm_rep (hx : Represents L x) (he : L.Perm M) : Represents M x := by
  obtain ⟨A,k,ha,hl⟩ := hx
  exact ⟨A,k,ha,hl.perm he⟩

theorem transfer_le (hp : q < p) (hx : Represents (withPair a p q R) x)
    (hy : Represents (withPair a (p-1) (q+1) R) y) : y ≤ x := by
  have hv : valid R := by
    obtain ⟨_,_,_,hr⟩ := hx
    exact ((valid_append ..).mp hr.pos).2
  obtain ⟨T,hr,ht⟩ := realize hv
  letI : FiniteDimensional ℂ (Chains p q) := Module.Finite.prod
  letI : FiniteDimensional ℂ (Chains (p-1) (q+1)) := Module.Finite.prod
  letI : FiniteDimensional ℂ (Fin (size R) → ℂ) := inferInstance
  exact ((jordan_deforms hp a).sum ht).le
    (((single_record a p).prod (single_record a q)).prod hr)
    (((single_record a (p-1)).prod (single_record a (q+1))).prod hr) hx hy

end FiniteHilbert.Segre.Deformation
