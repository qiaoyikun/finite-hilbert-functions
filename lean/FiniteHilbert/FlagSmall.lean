import FiniteHilbert.FlagSteps
import FiniteHilbert.SmallOrder

/-!
# Path counting from lists of covers

The order certificate gives a topological numbering. The total
recursion thus terminates after at most n steps on an n-element
order. For a prescribed length we recur directly on the length.
-/

namespace FiniteHilbert.Flags

variable {n : ℕ} (D : SmallOrder n)

theorem child_mem (i : Fin n) (x : D.Vertex) :
    x ∈ children (D.enum i) ↔ x ∈ (D.children i).map D.enum := by
  obtain ⟨j,rfl⟩ := D.enum.surjective x
  rw [List.mem_map_of_injective D.enum.injective]
  exact D.edge_iff _ _

theorem child_sum (i : Fin n) (w : D.Vertex → ℕ) :
    total (children (D.enum i)) w = ((D.children i).map (w ∘ D.enum)).sum := by
  rw [total_list _ ((D.distinct i).map D.enum.injective) (child_mem D i),List.map_map]

theorem child_nil (i : Fin n) : IsMin (D.enum i) ↔ D.children i = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h a ha
    exact h.not_lt ((D.edge_iff (D.enum a) _).mpr ha).lt
  intro h
  by_contra hn
  obtain ⟨y,hy⟩ := children_nonempty hn
  exact h y.idx ((D.edge_iff _ _).mp hy)

def paths : ℕ → Fin n → ℕ
  | 0, _ => 0
  | t+1, i => if D.children i = [] then 1 else ((D.children i).map (paths t)).sum

theorem ways_eq_paths (t : ℕ) (i : Fin n) (h : n ≤ i.val+t) :
    ways (D.enum i) = paths D t i := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [paths]
    split
    · rename_i he
      exact ways_min ((child_nil D i).mpr he)
    rename_i he
    rw [ways_step (mt (child_nil D i).mp he),child_sum]
    refine congrArg List.sum (List.map_congr_left fun j hj ↦ ih j ?_)
    have lt : i < j := D.sorted i j ((D.lt_iff (D.enum j) _).mp
      ((D.edge_iff _ _).mpr hj).lt)
    omega

def pathsAt : ℕ → Fin n → ℕ
  | 0, i => if D.children i = [] then 1 else 0
  | d+1, i => ((D.children i).map (pathsAt d)).sum

theorem waysAt_eq (d : ℕ) (i : Fin n) : waysAt d (D.enum i) = pathsAt D d i := by
  induction d generalizing i with
  | zero =>
    rw [pathsAt]
    split
    · exact waysAt_min ((child_nil D i).mpr ‹_›)
    exact waysAt_zero (mt (child_nil D i).mp ‹_›)
  | succ d ih =>
    rw [pathsAt,waysAt_step,child_sum]
    exact congrArg List.sum (List.map_congr_left fun j _ ↦ ih j)


def roots : List (Fin n) := (List.finRange n).filter (fun i ↦ decide (∀ j, i ∉ D.below j))

theorem max_sum (w : D.Vertex → ℕ) :
    total {x : D.Vertex | IsMax x} w = ((roots D).map (w ∘ D.enum)).sum := by
  have hd : (roots D).Nodup := (List.nodup_finRange _).filter _
  rw [total_list _ (hd.map D.enum.injective),List.map_map]
  intro x
  obtain ⟨j,rfl⟩ := D.enum.surjective x
  rw [List.mem_map_of_injective D.enum.injective]
  simpa [roots] using D.max_iff (D.enum j)

theorem small_count [NeZero n] :
    Nat.card (Flag D.Vertex) = ((roots D).map (paths D n)).sum := by
  haveI : Nonempty D.Vertex := ⟨D.enum 0⟩
  rw [flag_count,max_sum]
  exact congrArg List.sum (List.map_congr_left fun j _ ↦ ways_eq_paths D n j (by omega))

theorem small_length [NeZero n] (d : ℕ) :
    multiplicity D.Vertex d = ((roots D).map (pathsAt D d)).sum := by
  haveI : Nonempty D.Vertex := ⟨D.enum 0⟩
  rw [multiplicity_sum,max_sum]
  exact congrArg List.sum (List.map_congr_left fun j _ ↦ waysAt_eq D d j)

end FiniteHilbert.Flags
