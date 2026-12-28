import FiniteHilbert.AtomMatch
import FiniteHilbert.AtomSeparation

/-!
# Realizing the exceptional label permutations

Each sublist of the ordered labels represents one possible target set.
For degrees seven and eight the two finite tests are computed in the
kernel from integer partitions.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

def permitted (d : ℕ) (p : Equiv.Perm ℕ) : Prop :=
  p = Equiv.refl ℕ ∨ d = 7 ∧ p = Equiv.swap 2 3 ∨ d = 8 ∧ p = Equiv.swap 3 4

def checks (d : ℕ) (p : Equiv.Perm ℕ) : Bool :=
  (indices d).sublists.all fun l ↦ decide (Exact.code d l = Exact.code d (l.map p))

theorem seven : checks 7 (Equiv.swap 2 3) = true := by decide

theorem eight : checks 8 (Equiv.swap 3 4) = true := by decide

theorem permitted.checked {p : Equiv.Perm ℕ} (ht : permitted d p) : checks d p = true := by
  rcases ht with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [checks]
  · exact seven
  exact eight

theorem permitted.admissible {p : Equiv.Perm ℕ} (ht : permitted d p) : Admissible d p := by
  intro i hi
  rcases ht with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  all_goals
    rw [Equiv.swap_apply_def]
    unfold Valid at hi
    split_ifs <;> omega

theorem sublist (hv : Labels d J) :
    ∃ l ∈ (indices d).sublists, l.toFinset = J := by
  refine ⟨(indices d).filter (· ∈ J),List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext i
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (fun hi ↦ List.mem_toFinset.mp (mem_indices.mpr (hv i hi)))

theorem permitted_matching {p : Equiv.Perm ℕ} (ht : permitted d p) (e : k ≃ K) :
    Nonempty (Matching h g p) := by
  apply matching_of_codes h g ht.admissible e
  intro J hv
  obtain ⟨l,hl,rfl⟩ := sublist hv
  have he := of_decide_eq_true (List.all_eq_true.mp ht.checked l hl)
  have hs : l.toFinset.image p = (l.map p).toFinset := by ext; simp
  rw [hs,encard_code,encard_code,he]

theorem exists_iso (hd : 0 < d) {p : Equiv.Perm ℕ} (ht : permitted d p) (e : k ≃ K) :
    ∃ q : S ≃o T, action h g q = p := by
  obtain ⟨f⟩ := permitted_matching h g ht e
  exact ⟨lift hd ht.admissible f, action_lift hd ht.admissible f⟩

end FiniteHilbert.BinaryForms.Common
