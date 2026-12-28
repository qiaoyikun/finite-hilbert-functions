import FiniteHilbert.SegreScore
import Mathlib.Combinatorics.Enumerative.Partition

/-! Decompose a Segre record into integer partitions of its local multiplicities. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {t : K} {m : ℕ}

def parts : Blocks K → K → Multiset ℕ
  | [],_ => 0
  | (a,k)::L,t => if a = t then k ::ₘ parts L t else parts L t

theorem parts_count (L : Blocks K) (t : K) (m : ℕ) :
    (parts L t).count m = L.count (t,m) := by
  induction L with
  | nil => simp [parts]
  | cons z L ih =>
    obtain ⟨a,k⟩ := z
    by_cases h : a = t
    · subst a
      by_cases e : k = m
      · subst k; simp [parts,Multiset.count_cons,ih,List.count_cons]
      simp [parts,Multiset.count_cons,ih,List.count_cons,e,Ne.symm e]
    simp [parts,h,ih,List.count_cons]

theorem parts_iff : L.Perm M ↔ ∀ t, parts L t = parts M t := by
  rw [List.perm_iff_count]
  simp only [Multiset.ext,parts_count,Prod.forall]

theorem parts_sum (L : Blocks K) (t : K) : (parts L t).sum = total L t := by
  induction L with
  | nil => simp [parts,total]
  | cons z L ih =>
    obtain ⟨a,k⟩ := z
    by_cases h : a = t <;> simp [parts,h,total_cons,ih]

theorem parts_pos (hv : valid L) (h : m ∈ parts L t) : 0 < m := by
  have hc := Multiset.count_pos.mpr h
  rw [parts_count] at hc
  exact hv (t,m) (List.count_pos_iff.mp hc)

def partitionAt (hv : valid L) (ht : total L t = m) : Nat.Partition m :=
  ⟨parts L t,fun h ↦ parts_pos hv h,(parts_sum L t).trans ht⟩

theorem parts_add (L M : Blocks K) (t : K) :
    parts (L ++ M) t = parts L t + parts M t := by
  apply Multiset.ext.mpr
  simp [parts_count]

end FiniteHilbert.Segre.Collision
