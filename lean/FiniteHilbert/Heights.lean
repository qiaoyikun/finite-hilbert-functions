import FiniteHilbert.ChainQuery
import FiniteHilbert.FixedRanks
import FiniteHilbert.PencilLengths
import FiniteHilbert.Classification
import FiniteHilbert.UniqueRow

/-!
# Rankability and lengths of maximal chains

The two pencil orders fail to admit a rank function. The positive-tail
F9 order admits one, but its two maximal vertices have different ranks.
All other finite-type orders have one maximal chain length.
-/

open HilbertModality
namespace FiniteHilbert

namespace Row

variable {H : HF}

theorem ranks (r : Row H) (h : ¬ PencilFunction H) :
    Ranks r.diagram.V (fun n ↦ n ∈ r.heights) := by
  cases r <;> simp only [heights,List.mem_cons,List.not_mem_nil,or_false]
  case field | f1 => exact Ranks.fin 1 le_rfl
  case f2 n _ hn _ | f3 n hn => exact Ranks.fin n (by omega)
  case f4zero t _ => exact Ranks.fin (t+1) (by omega)
  case f4one t _ => exact Binary.ladder_ranks t
  case f4long t _ _ _ => exact Binary.triangle_ranks t
  case f5 => exact Ranks.fin 3 (by decide)
  case f6 => exact Fixed.f6_ranks
  case f7short => exact Fixed.f7short_ranks
  case f7long => exact Fixed.f7long_ranks
  case f8a => exact Fixed.f8_1_ranks
  case f8b => exact Fixed.f8_2_ranks
  case f8c => exact Fixed.f8_3_ranks
  case f9zero => exact (h (.inl rfl)).elim
  case f9tail => exact Fixed.f9tail_ranks
  case f10 m _ => exact Ternary.layers_ranks m
  case f11a => exact (h (.inr rfl)).elim
  case f11b => exact Ranks.fin 7 (by decide)
  case f12 => exact Fixed.f12_ranks

theorem hasLength_iff (r : Row H) (n : ℕ) :
    HasLength (Classes H) n ↔ n ∈ r.heights := by
  rw [length_congr r.iso]
  by_cases h : PencilFunction H
  · rcases h with rfl | rfl
    · rw [Subsingleton.elim r Row.f9zero]
      simpa only [heights,List.mem_cons,List.not_mem_nil,or_false] using Fixed.pencil_lengths n
    rw [Subsingleton.elim r Row.f11a]
    simpa only [heights,List.mem_cons,List.not_mem_nil,or_false] using Fixed.pencil_lengths n
  exact (r.ranks h).lengths n

theorem grade_iff (r : Row H) :
    Nonempty (GradeOrder ℕ (Classes H)) ↔ ¬PencilFunction H := by
  constructor
  · rintro ⟨g⟩ h
    apply Fixed.pencils_not_ranked
    rcases h with rfl | rfl
    · let e := Row.f9zero.iso
      exact ⟨GradeOrder.liftRight e e.strictMono fun _ _ ↦ (apply_covBy_apply_iff e).mpr⟩
    let e := Row.f11a.iso
    exact ⟨GradeOrder.liftRight e e.strictMono fun _ _ ↦ (apply_covBy_apply_iff e).mpr⟩
  intro h
  letI := r.finite
  obtain ⟨g⟩ := ((r.ranks h).map r.iso).gradeMin
  exact ⟨g.toGradeOrder⟩

theorem gradeMin_iff (r : Row H) :
    Nonempty (GradeMinOrder ℕ (Classes H)) ↔ ¬PencilFunction H := by
  letI := r.finite
  exact ⟨fun ⟨g⟩ ↦ r.grade_iff.mp ⟨g.toGradeOrder⟩,
    fun h ↦ ((r.ranks h).map r.iso).gradeMin⟩

/-- Purity and the existence of a rank function are separate assertions. -/
theorem pure_iff (r : Row H) :
    (∃! n, HasLength (Classes H) n) ↔ ¬PencilFunction H ∧ ¬Exceptional H := by
  simp only [r.hasLength_iff]
  constructor
  · rintro ⟨n,_,h⟩
    have he : ∀ i j, i ∈ r.heights → j ∈ r.heights → i = j :=
      fun i j hi hj ↦ (h _ hi).trans (h _ hj).symm
    constructor
    · rintro (rfl | rfl)
      · rw [Subsingleton.elim r Row.f9zero] at he
        exact (by decide : (4 : ℕ) ≠ 5) (he 4 5 (by decide) (by decide))
      rw [Subsingleton.elim r Row.f11a] at he
      exact (by decide : (4 : ℕ) ≠ 5) (he 4 5 (by decide) (by decide))
    rintro ⟨s,hs,rfl⟩
    rw [Subsingleton.elim r (Row.f9tail s hs)] at he
    exact (by decide : (5 : ℕ) ≠ 6) (he 5 6 (by simp [heights]) (by simp [heights]))
  rintro ⟨hp,he⟩
  cases r <;> simp only [heights,List.mem_singleton] <;> try exact ⟨_,rfl,fun _ h ↦ h⟩
  case f9zero => exact (hp (.inl rfl)).elim
  case f11a => exact (hp (.inr rfl)).elim
  case f9tail s hs => exact (he ⟨s,hs,rfl⟩).elim

end Row

namespace Calculator

theorem chains?_isSome (H : HF) :
    (chains? H).isSome ↔ Nonempty (Classes H) ∧ Finite (Classes H) := by
  rw [chains?,Option.isSome_map,row?_isSome,finite_list]

theorem chains?_correct {H : HF} {c : ChainData} (h : chains? H = some c) :
    c.lengths.Pairwise (· < ·) ∧
    (∀ n, n ∈ c.lengths ↔ HasLength (Classes H) n) ∧
    (c.ranked = true ↔ Nonempty (GradeMinOrder ℕ (Classes H))) := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_,fun n ↦ (r.hasLength_iff n).symm,?_⟩
  · cases r <;> simp [Row.heights]
  simp [r.gradeMin_iff,PencilFunction]

end Calculator

end FiniteHilbert
