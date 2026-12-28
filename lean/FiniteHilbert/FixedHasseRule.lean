import FiniteHilbert.FixedIntervals
import FiniteHilbert.BlockCoverRule

/-! The Hasse diagram in a regular chart is the diagram of labeled block transfers. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

theorem covers_profile (ha : Has A L) (hb : Has B M) :
    Covers A B ↔ ProfileCover L M := by
  rw [Covers,ProfileCover,limit_iff_dominance ha hb,limit_iff_dominance hb ha]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro he N hn hd h₁ h₂
    obtain ⟨C,hc⟩ := realize_record hn (hd.trans ha.size_eq)
    rw [← limit_iff_dominance hc ha,← limit_iff_dominance hb hc]
    exact he C (of_dominance ha hc h₁) (of_dominance hc hb h₂)
  intro he C h₁ h₂
  obtain ⟨g,hm⟩ := hb
  have gr := regular_source g (h₂.inclusion n)
  obtain ⟨N,hn⟩ := Segre.record (op gr)
  have hc : Has C N := ⟨gr,hn⟩
  have hb' : Has B M := ⟨g,hm⟩
  rw [limit_iff_dominance hc ha,limit_iff_dominance hb' hc]
  exact he N hn.pos (hc.size_eq.trans ha.size_eq.symm)
    ((limit_iff_dominance ha hc).mp h₁) ((limit_iff_dominance hc hb').mp h₂)

theorem covers_iff (ha : Has A L) (hb : Has B M) :
    Covers A B ↔ BlockCover L M :=
  (covers_profile ha hb).trans
    (block_cover_iff ha.valid hb.valid (ha.size_eq.trans hb.size_eq.symm))

end FiniteHilbert.SymSq.Fixed
