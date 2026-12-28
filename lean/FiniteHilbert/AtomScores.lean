import FiniteHilbert.AtomCodes

/-!
# Three numerical invariants of a two-point vertex

Use the truncated size (zero, one, many) for its exact singleton
and for each exact pair. Also count ordered pairs of other atoms
that share an upper cover with the chosen atom.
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

def indices (d : ℕ) := List.range' 1 (d/2)

def total (d : ℕ) (f : ℕ → ℕ) := ((indices d).map f).sum

def feasible (d i a b : ℕ) :=
  if i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ i+a+b ≤ d then 1 else 0

def score (d i : ℕ) : ℕ × ℕ × ℕ :=
  (Exact.code d [i],total d (fun j ↦ Exact.code d [i,j]),
    total d (fun a ↦ total d (feasible d i a)))

theorem mem_indices : i ∈ (indices d).toFinset ↔ Valid d i := by
  rw [List.mem_toFinset, indices,List.mem_range']
  unfold Valid
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  exact fun h ↦ ⟨i-1,by omega,by omega⟩

theorem total_map {f t : ℕ → ℕ}
    (he : ∀ i, Valid d i → f i = t (index h g q i)) : total d f = total d t := by
  have hn : (indices d).Nodup := List.nodup_range'
  rw [total,total,← List.sum_toFinset f hn,← List.sum_toFinset t hn]
  apply Finset.sum_equiv (action h g q)
  · intro i
    rw [mem_indices,mem_indices]
    refine ⟨index_valid h g q,fun hi ↦ ?_⟩
    have hj := index_valid g h q.symm (i := index h g q i) hi
    rwa [index_symm] at hj
  exact fun i hi ↦ he _ (mem_indices.mp hi)

theorem code_index (js : List ℕ) :
    Exact.code d js = Exact.code d (js.map (index h g q)) := by
  have he := code_map h g q js
  unfold Exact.code at *
  split_ifs at * <;> first | rfl | simp [Exact.readCode] at he

theorem feasible_map (hi : Valid d i) (ha : Valid d a) (hb : Valid d b) :
    feasible d i a b = feasible d (index h g q i) (index h g q a) (index h g q b) := by
  simp only [feasible,ne_eq,(index_inj h g q).eq_iff]
  by_cases ht : i ≠ a ∧ i ≠ b ∧ a ≠ b
  · have hc := colour_map h g q hi ha hb ht.1 ht.2.1 ht.2.2
    have f (n : ℕ) : colour d n ≠ 0 ↔ n ≤ d := by
      unfold colour
      split_ifs <;> simp_all
    simp only [← f,hc]
  apply if_congr _ rfl rfl
  simp only [ne_eq] at ht
  tauto

theorem score_map (hi : Valid d i) :
    score d i = score d (index h g q i) := by
  refine Prod.ext (code_index h g q [i]) (Prod.ext ?_ ?_)
  · exact total_map h g q fun j _ ↦ code_index h g q [i,j]
  exact total_map h g q fun a ha ↦ total_map h g q fun b hb ↦ feasible_map h g q hi ha hb

end FiniteHilbert.BinaryForms.Common
