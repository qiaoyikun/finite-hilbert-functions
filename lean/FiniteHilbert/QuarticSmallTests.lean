import FiniteHilbert.QuarticSample

/-!
# The shortest test at every depth for a quartic
-/
noncomputable section
open HilbertModality FiniteHilbert.CofiniteDiagram FiniteHilbert.Presentation
namespace FiniteHilbert.TerminalQuartic
open Vertex

open Diagrams BinaryForms Terminal
variable {m n : ℕ} {L : HF} (e : Vertex ≃o Classes L)

def testLabels : ℕ → List Label
  | 0 => []
  | 1 => [.pure,.triple,.regular none]
  | n+2 => sample (n+1)

def minimum : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | n+2 => n+5

def testSet (n : ℕ) : Set (Classes L) :=
  {x | ∃ l ∈ testLabels n, x = e l.vertex}

theorem labels_nodup (n : ℕ) : (testLabels n).Nodup := by
  match n with
  | 0 | 1 => decide
  | n+2 => exact sample_nodup _

theorem labels_length (n : ℕ) : (testLabels n).length = minimum n := by
  match n with
  | 0 | 1 => rfl
  | n+2 => exact sample_length _

theorem test_one_eq : testSet e 1 = e '' {Vertex.pure,triple,regular none} := by
  ext x
  simp [testSet,testLabels,Label.vertex,eq_comm]

theorem test_one_lower : IsLowerSet (testSet e 1) := by
  rw [test_one_eq]
  intro x y h hy
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  rw [e.le_iff_le,le_def] at h
  simp only [Set.mem_image,Set.mem_insert_iff,Set.mem_singleton_iff,
    e.injective.eq_iff,exists_eq_right] at hy ⊢
  rcases hy with rfl|rfl|rfl <;> cases v <;> simp_all [Below]

variable (hd : ∀ v, fiberDimension (e v) = 1 + level v)
include hd

theorem test_one : Tests (testSet e 1) 1 := by
  rw [tests_one,test_one_eq]
  intro x
  obtain ⟨v,rfl⟩ := e.surjective x
  have hx (w) (hw : w ∈ ({Vertex.pure,triple,regular none} : Set Vertex))
      (hl : level w = level v) : ∃ y ∈ e '' {Vertex.pure,triple,regular none},
        orbitDimension y = orbitDimension (e v) :=
    ⟨e w,Set.mem_image_of_mem e hw,by rw [orbit_shift,orbit_shift,hd,hd,hl]⟩
  cases v with
  | pure => exact hx Vertex.pure (by simp) rfl
  | triple | double => exact hx triple (by simp) rfl
  | regular t => exact hx (regular none) (by simp) rfl

theorem test_one_min {S : Set (Classes L)} (hf : S.Finite)
    (ht : Tests S 1) : 3 ≤ S.ncard := by
  have hc (v : Vertex) (i : Fin 1) :
      orbitDimension ((fun _ : Fin 1 ↦ e v) i) = level v + (1+offset L) := by
    rw [orbit_shift,hd]; omega
  have hi (v) : Function.Injective (fun _ : Fin 1 ↦ e v) :=
    Function.injective_of_subsingleton _
  exact ht.three_levels hf (by simp [level]) (by simp [level])
    le_rfl (hi Vertex.pure) (hc _) le_rfl (hi triple) (hc _)
    le_rfl (hi (regular none)) (hc _)

theorem test_spec (n : ℕ) :
    (testSet e n).Finite ∧ IsLowerSet (testSet e n) ∧ Tests (testSet e n) n ∧
    (testSet e n).ncard = minimum n ∧
    ∀ S : Set (Classes L), S.Finite → Tests S n → minimum n ≤ S.ncard := by
  match n with
  | 0 =>
    have he : testSet e 0 = ∅ := by ext; simp [testSet,testLabels]
    rw [he]
    exact ⟨Set.finite_empty,isLowerSet_empty,tests_zero _,Set.ncard_empty _,
      fun _ _ _ ↦ Nat.zero_le _⟩
  | 1 =>
    refine ⟨?_,test_one_lower e,test_one e hd,?_,fun _ ↦ test_one_min e hd⟩
    · rw [test_one_eq]; exact (Set.toFinite _).image e
    rw [test_one_eq,Set.ncard_image_of_injective _ e.injective,
      Set.ncard_insert_of_notMem (by simp),Set.ncard_pair (by simp)]
    rfl
  | m+2 =>
    exact ⟨(sample_size e _).1,Shape.sample_lower (sample_contains e hd (m+1)),
      sample_tests e hd (m+1),(sample_size e _).2,
      fun _ hf ht ↦ sample_lower_bound e hd hf (by omega) ht⟩

end FiniteHilbert.TerminalQuartic
