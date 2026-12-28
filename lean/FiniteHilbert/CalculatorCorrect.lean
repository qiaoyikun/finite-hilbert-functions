import FiniteHilbert.Calculator
import FiniteHilbert.Classification

open HilbertModality
namespace FiniteHilbert.Calculator

/-!
# Correctness of the two executable queries

The guarantee is for the actual output list. Labels are structured keys.
The separate pretty-printer supplies the notation of the printed diagrams.
-/

variable {H : HF}

/-- All labels are used exactly once. Every edge has genuine endpoints,
and paths of length at least zero give exactly the degenerations. -/
structure Correct (H : HF) (D : Result) : Prop where
  distinct : (keys D.graph).Nodup
  irredundant : (pairs D.graph).Nodup
  lengths : sizes D.graph = D.counts
  counts : (Nat.card (Classes H),coverCount (Classes H)) = D.counts
  components : Nat.card (Components H) = D.components
  labels : ∃ f : Classes H → Key, Function.Injective f ∧
    (∀ k, k ∈ keys D.graph ↔ ∃ a, f a = k) ∧
    (∀ u v, edge D.graph u v ↔ ∃ a b, Arrow a b ∧ f a = u ∧ f b = v) ∧
    ∀ a b, path D.graph (f a) (f b) ↔ Degenerates (rep a).val (rep b).val

theorem result_correct (r : Row H) : Correct H (result r) := by
  let D := listRow r
  let f : Classes H → Key := D.name ∘ r.iso.symm
  refine ⟨D.keys_distinct,D.pairs_distinct,D.sizes_table.trans
    (Prod.ext r.statistics.vertices r.statistics.covers),
    Prod.ext r.counts.vertices r.counts.covers,r.components,
    f,D.unique.comp r.iso.symm.injective,?_,?_,?_⟩
  · intro k
    rw [show (result r).graph = D.table from rfl,D.mem_keys]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨r.iso x,by simp [f]⟩
    exact fun ⟨a,ha⟩ ↦ ⟨r.iso.symm a,ha⟩
  · intro u v
    rw [show (result r).graph = D.table from rfl,D.edges]
    constructor
    · rintro ⟨x,y,he,rfl,rfl⟩
      exact ⟨r.iso x,r.iso y,(r.arrow_iff _ _).mpr he,by simp [f]⟩
    rintro ⟨a,b,h,ha,hb⟩
    exact ⟨r.iso.symm a,r.iso.symm b,(apply_covBy_apply_iff r.iso.symm).mpr h,ha,hb⟩
  intro a b
  exact (D.path_iff (r.iso.symm a) (r.iso.symm b)).trans
    (r.iso.symm.le_iff_le.trans (le_iff b a))

theorem counts?_correct (H : HF) (w : ℕ × ℕ) :
    counts? H = some w ↔ Nonempty (Classes H) ∧ Finite (Classes H) ∧
      (Nat.card (Classes H),coverCount (Classes H)) = w := by
  rw [counts?,Option.map_eq_some_iff]
  constructor
  · rintro ⟨r,_,rfl⟩
    exact ⟨((finite_list H).mpr r.shape).1,r.finite,(result_correct r).counts⟩
  rintro ⟨hn,hf,rfl⟩
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp
    ((row?_isSome H).mpr ((finite_list H).mp ⟨hn,hf⟩))
  exact ⟨r,hr,(result_correct r).counts.symm⟩

theorem finite_iff (H : HF) :
    (∃ D, solve H = .finite D) ↔ Nonempty (Classes H) ∧ Finite (Classes H) := by
  rw [finite_list,← row?_isSome]
  unfold solve
  cases row? H with
  | none => cases admissibleTest H <;> simp
  | some r => simp

theorem finite_correct {D : Result} (h : solve H = .finite D) : Correct H D := by
  unfold solve at h
  split at h
  · obtain rfl := Answer.finite.inj h
    exact result_correct _
  split at h <;> contradiction

theorem empty_iff (H : HF) : solve H = .empty ↔ IsEmpty (Classes H) := by
  rw [← not_nonempty_iff,classes_nonempty_iff]
  unfold solve
  cases row? H with
  | none => simp [Admissible]
  | some r =>
    have ha := (classes_nonempty_iff H).mp ((finite_list H).mpr r.shape).1
    simp [ha]

theorem continuum_iff (H : HF) :
    solve H = .continuum ↔ Nonempty (Classes H ≃ ℂ) := by
  have h : Infinite (Classes H) ↔ Nonempty (Classes H ≃ ℂ) := by
    refine ⟨infinite_classes_continuum,?_⟩
    rintro ⟨e⟩
    exact Infinite.of_injective _ e.symm.injective
  rw [← h,← not_finite_iff_infinite]
  by_cases he : Nonempty (Classes H)
  · have hfin := (finite_iff H).trans (and_iff_right he)
    rw [← hfin]
    have hn : solve H ≠ .empty := mt (empty_iff H).mp (not_isEmpty_iff.mpr he)
    cases hx : solve H with
    | empty => exact (hn hx).elim
    | continuum => simp
    | finite => simp
  haveI := not_nonempty_iff.mp he
  rw [(empty_iff H).mpr this]
  exact iff_of_false (by simp) (not_not.mpr inferInstance)

/-- All outputs, for arbitrary input, with no promise of admissibility. -/
theorem solve_correct (H : HF) :
    (solve H = .empty ↔ IsEmpty (Classes H)) ∧
    (solve H = .continuum ↔ Nonempty (Classes H ≃ ℂ)) ∧
    ((∃ D, solve H = .finite D) ↔ Nonempty (Classes H) ∧ Finite (Classes H)) ∧
    ∀ D, solve H = .finite D → Correct H D :=
  ⟨empty_iff H,continuum_iff H,finite_iff H,fun _ ↦ finite_correct⟩

end FiniteHilbert.Calculator
