import FiniteHilbert.RankDiagramQuery
import FiniteHilbert.MarkedRankListings

/-! Every returned key has the indicated meaning on the class quotient. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {n b : ℕ} {a : Option ℕ} {g : Table}

theorem rankQuery_named (hg : (rankQuery n b a).graph = some g) :
    NamedTable (rankFamily n b a) g (rankMeaning n b a) := by
  rcases rankQuery_graph_cases hg with ⟨rfl,hb,hn,hf,rfl⟩ | ⟨m,rfl,h,hf,rfl⟩ | ⟨he,rfl⟩
  · exact exact_named hb hn hf
  · exact joint_named h hf
  rw [he]
  exact named_empty _

theorem rankQuery_certificate (hg : (rankQuery n b a).graph = some g) :
    TableCorrect (rankFamily n b a) g ∧
    NamedCorrect (rankFamily n b a) g (rankMeaning n b a) :=
  ⟨rankQuery_correct hg,(rankQuery_named hg).correct rankFamily_arrow⟩

theorem rankQuery_lookup (hg : (rankQuery n b a).graph = some g) (k : Key) :
    k ∈ keys g ↔ ∃! x : rankFamily n b a, rankMeaning n b a k x.val :=
  (rankQuery_certificate hg).2.lookup k

theorem rankQuery_compare (hg : (rankQuery n b a).graph = some g)
    {u v : Key} {x y : rankFamily n b a}
    (hx : rankMeaning n b a u x.val) (hy : rankMeaning n b a v y.val) :
    (edge g u v ↔ Arrow x.val y.val) ∧ (Calculator.path g u v ↔ y.val ≤ x.val) :=
  (rankQuery_certificate hg).2.compare hx hy

end FiniteHilbert.Segre.Kronecker
