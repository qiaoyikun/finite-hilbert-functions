import FiniteHilbert.CyclicPairCalculator
import FiniteHilbert.SimpleRegularEdges

/-! The two-variable case is the cyclic pair itself. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m k i N : ℕ} {prev : Array ℕ}
open Four
variable {u : Vec n} {x : Classes [1,n,2]}

def simpleStats (n : ℕ) : ℕ × ℕ :=
  if n = 2 then pairStats 2 1
  else
    let a := countTable n
    let p := a.getD (n-1) 0
    (a.getD n 0 + p, tableEdges a n + tableEdges a (n-1) + p)

theorem simple_two {v : Vec 2} {y : Classes [1,2,2]} (hv : Function.Injective v)
    (hy : Represents (singles v) y) :
    y = cyclicPair (by decide : 0 < 1) (by decide : 1 < 2) := by
  apply (hy.eq_iff (pair_rep _ _)).mpr
  obtain ⟨a,b,c,d,hd,h₁,h₂,e₁,e₂⟩ := to_two (hv.ne (show (0:Fin 2) ≠ 1 by decide))
  change Match [(v 0,1),(v 1,1)] [(0,1),(1,1)]
  exact ⟨a,b,c,d,hd,by simp [Avoids,h₁,h₂],by simp [moved,e₁,e₂]⟩

theorem simpleStats_spec (hn : 2 ≤ n) (hu : Function.Injective u) (hx : Represents (singles u) x) :
    simpleStats n = ((regularBelow x).ncard,inside (regularBelow x)) := by
  by_cases h : n = 2
  · subst n
    rw [simple_two hu hx]
    exact pairStats_spec (by decide) (by decide)
  have ht : 3 ≤ n := by omega
  rw [simple_count ht hu hx,simple_edges ht hu hx,simpleStats,if_neg h]
  simp only [table_spec le_rfl,table_spec (Nat.sub_le n 1),
    tableEdges_spec le_rfl,tableEdges_spec (Nat.sub_le n 1)]

end FiniteHilbert.Segre.Collision
