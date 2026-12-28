import FiniteHilbert.PowerSumArrays
import FiniteHilbert.PowerSumRoots

/-! Evaluate expressions at the unknown roots through a bounded coefficient vector. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k i : ℕ}
variable {φ : K →+* L} {u : Fin d → L} {a b : ℕ → K}

variable {A B : Array K} {z : L}

structure System (d : ℕ) (K : Type*) where
  coeff : ℕ → K
  powers : ℕ → K

def system (d : ℕ) (c : ℕ → K) : System d K :=
  let b := get (save d c)
  ⟨b, get (sums d b d)⟩

variable {S : System d K}

structure Represents (φ : K →+* L) (S : System d K) (u : Fin d → L) : Prop where
  coeff : ∀ j ≤ d, φ (S.coeff j) = (characteristic u).coeff j
  sums : ∀ j ≤ d, φ (S.powers j) = powerSum u j

theorem represents (h : ∀ j ≤ d, φ (a j) = (characteristic u).coeff j) :
    Represents φ (system d a) u := by
  have hb : ∀ j ≤ d, φ (get (save d a) j) = (characteristic u).coeff j :=
    fun j hj ↦ by rw [get_save _ hj,h _ hj]
  exact ⟨hb,fun _ hi ↦ sums_spec hb hi⟩

def val (d : ℕ) (φ : K →+* L) (z : L) (A : Array K) :=
  ∑ j ∈ Finset.range d, φ (get A j) * z^j

def const (d : ℕ) (b : K) := save d fun i ↦ if i = 0 then b else 0

def plus (d : ℕ) (A B : Array K) := save d fun i ↦ get A i + get B i

def minus (d : ℕ) (A B : Array K) := save d fun i ↦ get A i - get B i

def scale (d : ℕ) (c : K) (A : Array K) := save d fun i ↦ c * get A i

theorem val_save (a : ℕ → K) :
    val d φ z (save d a) = ∑ j ∈ Finset.range d, φ (a j) * z^j :=
  Finset.sum_congr rfl fun _ hj ↦ by rw [get_save _ (Finset.mem_range.mp hj).le]

theorem val_const (hd : 0 < d) (b : K) : val d φ z (const d b) = φ b := by
  rw [const,val_save,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · simp
  intro i _ hi
  simp [hi]

theorem val_plus (A B : Array K) :
    val d φ z (plus d A B) = val d φ z A + val d φ z B := by
  simp only [plus,val_save,map_add,add_mul,Finset.sum_add_distrib]
  rfl

theorem val_minus (A B : Array K) :
    val d φ z (minus d A B) = val d φ z A - val d φ z B := by
  simp only [minus,val_save,map_sub,sub_mul,Finset.sum_sub_distrib]
  rfl

theorem val_scale (c : K) (A : Array K) :
    val d φ z (scale d c A) = φ c * val d φ z A := by
  rw [scale,val_save]
  simp only [val,map_mul,mul_assoc,Finset.mul_sum]

end FiniteHilbert.Moments
