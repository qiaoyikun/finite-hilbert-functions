import FiniteHilbert.FlagTop

/-!
# Summing over an explicitly described set of vertices

All sums use the actual carrier. A list can evaluate them after
one proves that it omits and repeats no vertex in the set.
-/

noncomputable section
namespace FiniteHilbert.Flags

variable {P Q : Type*} [Finite P] [Finite Q]

def total (S : Set P) (w : P → ℕ) : ℕ := ∑ x ∈ (Set.toFinite S).toFinset, w x

theorem total_subtype (S : Set P) [Fintype S] (w : P → ℕ) :
    total S w = ∑ x : S, w x :=
  Finset.sum_subtype _ (fun _ ↦ Set.Finite.mem_toFinset _) _

theorem total_eq {S : Set P} {T : Set Q} (e : S ≃ T)
    {w : P → ℕ} {v : Q → ℕ} (h : ∀ x : S, w x = v (e x)) :
    total S w = total T v := by
  letI := Fintype.ofFinite S
  letI := Fintype.ofFinite T
  rw [total_subtype,total_subtype]
  exact Fintype.sum_equiv e _ _ h

theorem total_congr {S : Set P} {w v : P → ℕ} (h : ∀ x ∈ S, w x = v x) :
    total S w = total S v :=
  Finset.sum_congr rfl fun _ hx ↦ h _ ((Set.Finite.mem_toFinset _).mp hx)

@[simp] theorem total_empty (w : P → ℕ) : total ∅ w = 0 := by
  simp [total]

@[simp] theorem total_one (x : P) (w : P → ℕ) : total {x} w = w x := by
  simp [total]

theorem total_insert {S : Set P} {a : P} (h : a ∉ S) (w : P → ℕ) :
    total (insert a S) w = w a + total S w := by
  classical
  rw [total,total,Set.Finite.toFinset_insert,Finset.sum_insert]
  simpa

theorem total_image (S : Set P) {e : P → Q} (h : Function.Injective e) (w : Q → ℕ) :
    total (e '' S) w = total S (w ∘ e) := by
  classical
  rw [total,total,Set.Finite.toFinset_image _ (Set.toFinite S)]
  exact Finset.sum_image h.injOn

theorem total_list {S : Set P} (l : List P) (hl : l.Nodup)
    (h : ∀ x, x ∈ S ↔ x ∈ l) (w : P → ℕ) : total S w = (l.map w).sum := by
  classical
  have he : (Set.toFinite S).toFinset = l.toFinset := by ext x; simp [h x]
  rw [total,he,List.sum_toFinset _ hl]

end FiniteHilbert.Flags
