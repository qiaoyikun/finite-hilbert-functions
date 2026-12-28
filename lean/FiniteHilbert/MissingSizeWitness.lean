import FiniteHilbert.MissingSizeRecords
import FiniteHilbert.MinorMaximum
import FiniteHilbert.MinorFullSpace

/-! Realize a pair of regular algebras agreeing in every other minor size. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
open FiniteHilbert.RegularPencil FiniteHilbert.Congruence FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.MinorSharp

variable {n k : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}

structure Witness (k : ℕ) (A B : Projection n 2) (a b : Classes [1,n,2]) : Prop where
  repA : law A ∈ orbit a
  repB : law B ∈ orbit b
  regA : a ∉ locus n
  regB : b ∉ locus n
  distinct : a ≠ b
  rest : ∀ i, i ≠ k → system A i = system B i

theorem witness (h : required n k) :
    ∃ (A B : Projection n 2) (a b : Classes [1,n,2]), Witness k A B a b := by
  obtain ⟨L,M,u⟩ := records h
  obtain ⟨a,ha⟩ := (admissible_iff u.sizeL).mp u.admissibleL
  obtain ⟨b,hb⟩ := (admissible_iff u.sizeM).mp u.admissibleM
  have hn : a ≠ b := mt (ha.eq_iff hb).mp u.distinct
  obtain ⟨A,f,ha,hl⟩ := ha
  obtain ⟨B,g,hb,hm⟩ := hb
  refine ⟨A,B,a,b,ha,hb,?_,?_,hn,?_⟩
  · exact fun e ↦ (regular_at A first).mp f (congrFun ((determinant_zero ha).mpr e) _)
  · exact fun e ↦ (regular_at B first).mp g (congrFun ((determinant_zero hb).mpr e) _)
  intro i hi
  by_cases he : i ≤ n
  · apply (system_eq_iff f g he he).mpr
    intro t
    rw [← coe_orderAt f t he,← coe_orderAt g t he,
      u.agree t (profile_pair f hl t) (profile_pair g hm t) i he hi]
  rw [too_large (lt_of_not_ge he),too_large (lt_of_not_ge he)]

end FiniteHilbert.Segre.MinorSharp
