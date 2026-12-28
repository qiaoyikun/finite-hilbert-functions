import FiniteHilbert.OrderSolutions
import FiniteHilbert.OrderException

/-!
# Recovering every finite Hilbert function from three integers

First decode a possible unlabelled order. At the pair (9,11) the
length decides which order can occur. To reject impossible pairs we
recompute the counts of the proposed order and check its length.
-/

open HilbertModality FiniteHilbert.OrderShape
namespace FiniteHilbert.Inverse

def numbers : OrderShape → ℕ × ℕ
  | .chain n => (n,n-1)
  | .ladder t => (2*(t+1)+1,3*(t+1)-1)
  | .triangle t => ((t+1)*(t+4)/2,(t+1)^2+(t+1)-1)
  | .sevenShort => (13,22)
  | .sevenLong => (14,24)
  | .eightB => (6,6)
  | .eightC => (9,10)
  | .pencil => (8,9)
  | .nineTail => (18,31)
  | .layers m => (6*(m+3)-2,12*(m+3)-11)
  | .twelve => (10,13)

theorem numbers_row {H : HF} (r : Row H) : numbers r.orderShape = Length.size H := by
  rw [Length.size_of_row r]
  cases r
  case f4long t s ht hs =>
    rw [Row.orderShape]
    split
    · subst t
      rfl
    rfl
  all_goals rfl

def decode (l v e : ℕ) : OrderShape :=
  identify v e (if l = 10 then 4 else 5)

theorem decode_row {H : HF} (r : Row H) :
    decode H.sum (Length.size H).1 (Length.size H).2 = r.orderShape := by
  rw [decode, ← recover r]
  by_cases he : Length.size H = (9,11)
  · have hc := exception_counts r he
    congr 1
    split <;> omega
  exact identify_independent he _ _

/-- Output compressed coefficient lists, in family order. -/
def solve (l v e : ℕ) : List Solution :=
  let d := decode l v e
  if numbers d = (v,e) then solutions l d else []

theorem solve_nodup (l v e : ℕ) : ((solve l v e).map Solution.expand).Nodup := by
  simp only [solve]
  split
  · exact solutions_nodup _ _
  simp

theorem solve_mem (H : HF) (l v e : ℕ) :
    H ∈ (solve l v e).map Solution.expand ↔
      H ∈ Length.functions l ∧ Length.size H = (v,e) := by
  simp only [solve]
  constructor
  · split
    · rename_i hn
      intro h
      obtain ⟨r,hl,hd⟩ := (solutions_mem H _ _).mp h
      refine ⟨Length.mem_functions.mpr ⟨(classification_theorem H).1.mpr ⟨r⟩,hl⟩,?_⟩
      rw [← numbers_row r,hd,hn]
    simp
  rintro ⟨hf,hp⟩
  obtain ⟨h,hl⟩ := Length.mem_functions.mp hf
  obtain ⟨r⟩ := (classification_theorem H).1.mp h
  have hd : decode l v e = r.orderShape := by
    simpa only [hl,hp] using decode_row r
  rw [hd, numbers_row r, if_pos hp, solutions_mem]
  exact ⟨r,hl,rfl⟩

/-- An intrinsic formulation in terms of the order of another stratum. -/
theorem solve_order {K : HF} (s : Row K) (H : HF) :
    H ∈ (solve K.sum s.numbers.1 s.numbers.2).map Solution.expand ↔
      H.sum = K.sum ∧ Nonempty (Classes H ≃o Classes K) := by
  rw [solve_mem, Prod.mk.eta, ← Length.size_of_row s]
  constructor
  · rintro ⟨h,hp⟩
    obtain ⟨h,hl⟩ := Length.mem_functions.mp h
    obtain ⟨r⟩ := (classification_theorem H).1.mp h
    exact ⟨hl,(fixed_length r s (.inl hl)).mpr hp⟩
  rintro ⟨hl,⟨q⟩⟩
  obtain ⟨hne,hfin⟩ := (classification_theorem K).1.mpr ⟨s⟩
  exact ⟨Length.mem_functions.mpr
    ⟨⟨hne.map q.symm,Finite.of_equiv _ q.symm.toEquiv⟩,hl⟩,(invariants q).1⟩

end FiniteHilbert.Inverse
