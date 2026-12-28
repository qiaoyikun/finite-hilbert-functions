import FiniteHilbert.Length

/-!
# Candidates for the largest finite diagram of given length

For length at least seven the only candidates are the two-component
row, a block of twos after three, and the largest long binary triangle.
A run-length representation avoids writing out the Hilbert functions.
-/

open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length.Maxima

structure Pattern where
  start : HF
  twos : ℕ
  ones : ℕ
  deriving DecidableEq, Repr

def Pattern.expand (u : Pattern) : HF := u.start ++ block 2 u.twos ++ block 1 u.ones

inductive Kind where
  | classes
  | covers
  deriving DecidableEq, Repr

def Kind.get : Kind → ℕ × ℕ → ℕ
  | .classes => Prod.fst
  | .covers => Prod.snd

inductive Family where
  | tail
  | twos
  | grid
  deriving DecidableEq, Repr

open Family

def widthIndex (l : ℕ) := (l+1)/4

def Family.form (l : ℕ) : Family → Pattern
  | tail => ⟨[1,3],1,l-6⟩
  | twos => ⟨[1,3],(l-4)/2,0⟩
  | grid => ⟨[1],widthIndex l,l-1-2*widthIndex l⟩

def gridSize (m : ℕ) := (m*(m+3)/2,m^2+m-1)

def Family.numbers (l : ℕ) : Family → ℕ × ℕ
  | tail => (18,31)
  | twos => (3*l-8,6*l-23)
  | grid => gridSize (widthIndex l)

/-- For length eight the F10 row exists but has fewer vertices and
covers than the F9 tail. We omit it from the candidates. -/
abbrev Eligible (l : ℕ) := 10 ≤ l ∧ (l%6 = 2 ∨ l%6 = 4)

def Family.Allowed (l : ℕ) : Family → Prop
  | twos => Eligible l
  | _ => True

variable {l : ℕ}

theorem realized (hl : 7 ≤ l) (c : Family) (hc : c.Allowed l) :
    (c.form l).expand ∈ functions l ∧ size (c.form l).expand = c.numbers l := by
  suffices h : ∃ r : Row (c.form l).expand, (c.form l).expand.sum = l ∧
      r.numbers = c.numbers l by
    obtain ⟨r,hs,hv⟩ := h
    exact ⟨mem_functions.mpr ⟨(finite_list _).mpr r.shape,hs⟩,(size_of_row r).trans hv⟩
  cases c with
  | tail =>
    change ∃ r : Row ([1,3,2] ++ block 1 (l-6)), _ ∧ _
    exact ⟨.f9tail _ (by omega),by simp [Family.form,Pattern.expand]; omega,rfl⟩
  | twos =>
    change Eligible l at hc
    have he : (l-4)/2 = (l-8)/2+2 := by omega
    have hm : ((l-8)/2+2)%3 ≠ 1 := by unfold Eligible at hc; omega
    have h : (twos.form l).expand = [1,3] ++ block 2 ((l-8)/2+2) := by
      simp only [Family.form,Pattern.expand,he,show block 1 0 = [] from rfl,List.append_nil]
    rw [h]
    refine ⟨.f10 _ hm,?_,?_⟩
    · simp
      unfold Eligible at hc
      omega
    simp only [Row.numbers,Family.numbers,Prod.mk.injEq]
    unfold Eligible at hc
    omega
  | grid =>
    let t := (l-3)/4
    have he : widthIndex l = t+1 := by unfold widthIndex t; omega
    have ht : 1 ≤ t := by unfold t; omega
    have hs : 2*t ≤ l-1-2*(t+1) := by unfold t; omega
    have h : (grid.form l).expand = [1,2] ++ block 2 t ++ block 1 (l-1-2*(t+1)) := by
      rw [Family.form,Pattern.expand]
      simp only [he]
      rfl
    rw [h,Family.numbers,he]
    refine ⟨.f4long t _ ht hs,?_,rfl⟩
    simp
    omega

end FiniteHilbert.Length.Maxima
