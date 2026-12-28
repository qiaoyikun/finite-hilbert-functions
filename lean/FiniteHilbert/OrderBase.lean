import FiniteHilbert.PeakForms
import FiniteHilbert.OrderLengths

/-!
# Canonical representatives of finite orders at fixed length

For each non-singleton order we first give a Hilbert function in the
format of the maxima calculator. The extras are handled separately.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Inverse

def Fits (l : ℕ) (d : OrderShape) (H : HF) : Prop :=
  ∃ r : Row H, H.sum = l ∧ r.orderShape = d

theorem fits_of {l : ℕ} {d : OrderShape} {H : HF} (r : Row H) (hl : H.sum = l)
    (e : r.orderShape = d) : Fits l d H := ⟨r,hl,e⟩

theorem Fits.allowed {l : ℕ} {d : OrderShape} {H : HF} (h : Fits l d H) :
    OrderShape.allowed l d := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact OrderShape.allowed_row r

def base (l : ℕ) : OrderShape → Pattern
  | .chain n => ⟨[1,n],0,l-n-1⟩
  | .ladder t | .triangle t => ⟨[1,2],t,l-2*t-3⟩
  | .sevenShort | .sevenLong => ⟨[1,2,3,2],0,l-8⟩
  | .eightB => ⟨[1,2,3,3,3],0,0⟩
  | .eightC => ⟨[1,2,3,3,3,3],0,0⟩
  | .pencil => ⟨if l = 6 then [1,3,2] else [1,3,4],0,0⟩
  | .nineTail => ⟨[1,3,2],0,l-6⟩
  | .layers m => ⟨[1,3],m+2,0⟩
  | .twelve => ⟨[1,3,6],0,l-10⟩

theorem base_fits {l : ℕ} {d : OrderShape} (h : OrderShape.allowed l d)
    (hd : d ≠ .chain 1) : Fits l d (base l d).expand := by
  cases d <;> simp only [OrderShape.allowed] at h
  case chain n =>
    simp at hd
    exact fits_of (Row.f2 n (l-n-1) (by omega) (by omega)) (by simp [base, Pattern.expand]; omega) rfl
  case ladder t =>
    by_cases hs : l = 2*t+4
    · rw [base,Pattern.expand,show l-2*t-3 = 1 by omega]
      exact fits_of (Row.f4one t (by omega)) (by simp [base, Pattern.expand]; omega) rfl
    have ht : t = 1 := by omega
    subst t
    exact fits_of (Row.f4long 1 (l-2*1-3) le_rfl (by omega)) (by simp [base, Pattern.expand]; omega) rfl
  case triangle t =>
    refine fits_of (Row.f4long t (l-2*t-3) (by omega) (by omega)) (by simp [base, Pattern.expand]; omega) ?_
    rw [Row.orderShape,if_neg (by omega)]
  case sevenShort => subst l; exact fits_of Row.f7short rfl rfl
  case sevenLong => exact fits_of (Row.f7long (l-8) (by omega)) (by simp [base, Pattern.expand]; omega) rfl
  case eightB => subst l; exact fits_of Row.f8b rfl rfl
  case eightC => subst l; exact fits_of Row.f8c rfl rfl
  case pencil =>
    rcases h with rfl | rfl
    · exact fits_of Row.f9zero rfl rfl
    · exact fits_of Row.f11a rfl rfl
  case nineTail => exact fits_of (Row.f9tail (l-6) (by omega)) (by simp [base, Pattern.expand]; omega) rfl
  case layers m =>
    simp only [base, Pattern.expand, block, List.replicate_zero, List.append_nil]
    exact fits_of (Row.f10 m h.1) (by simp [base, Pattern.expand]; omega) rfl
  case twelve => exact fits_of (Row.f12 (l-10) (by omega)) (by simp [base, Pattern.expand]; omega) rfl

end FiniteHilbert.Inverse
