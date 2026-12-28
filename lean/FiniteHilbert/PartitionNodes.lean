import FiniteHilbert.ColumnPartition
import FiniteHilbert.IsolateLabel

/-! Regular classes with prescribed partitions on a singleton or an ordered pair. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

theorem root_iff_total (hv : valid L) : t ∈ rootsOf L ↔ 0 < total L t :=
  ⟨total_pos hv,fun h ↦ by_contra fun hh ↦ h.ne' (total_off hh)⟩

theorem label_roots (hm : 0 < m) (a : ℂ) (P : Nat.Partition m) :
    rootsOf (atLabel a P) = {a} := by
  ext t
  rw [root_iff_total (label_valid _ _),label_total]
  by_cases h : a = t <;> simp [h,hm,eq_comm]

def atPair (a b : ℂ) (P : Nat.Partition m) (Q : Nat.Partition r) :=
  atLabel a P ++ atLabel b Q

theorem duo_valid (a b : ℂ) (P : Nat.Partition m) (Q : Nat.Partition r) :
    valid (atPair a b P Q) := valid_append _ _ |>.mpr ⟨label_valid _ _,label_valid _ _⟩

theorem duo_size (a b : ℂ) (P : Nat.Partition m) (Q : Nat.Partition r) :
    size (atPair a b P Q) = m + r := by rw [atPair,size_append,label_size,label_size]

theorem duo_roots (hm : 0 < m) (hr : 0 < r) (a b : ℂ) (P : Nat.Partition m) (Q : Nat.Partition r) :
    rootsOf (atPair a b P Q) = {a,b} := by
  have h : rootsOf (atPair a b P Q) = rootsOf (atLabel a P) ∪ rootsOf (atLabel b Q) := by
    simp [atPair,rootsOf]
  rw [h,label_roots hm,label_roots hr]
  ext; simp

abbrev NonColumn (n : ℕ) := {P : Nat.Partition n // P ≠ columnPartition n}

def oneList (P : NonColumn n) : Lists n :=
  ⟨atLabel 0 P.val,(label_admissible _ _).mpr P.property,label_size ..⟩

def oneNode (P : NonColumn n) := (oneList P).point

theorem one_rep (P : NonColumn n) : Represents (atLabel 0 P.val) (oneNode P) :=
  (oneList P).represents

def duoList (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) : Lists n :=
  ⟨atPair 0 1 P Q,admissible_of_two (duo_valid _ _ _ _) (by rw [duo_roots hm hr]; simp),
    (duo_size ..).trans hs⟩

def duoNode (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) := (duoList hm hr hs P Q).point

theorem duo_rep (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) : Represents (atPair 0 1 P Q) (duoNode hm hr hs P Q) :=
  (duoList hm hr hs P Q).represents

end FiniteHilbert.Segre.Collision
