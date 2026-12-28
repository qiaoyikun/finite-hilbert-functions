import FiniteHilbert.OrderDistinct
import FiniteHilbert.OrderFull

/-!
# All Hilbert functions with a specified order and length

One record stores either the two positive truncation parameters or
a fixed start followed by blocks of twos and ones. The list has no
repetitions even after expansion and does not require realizability.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Inverse

inductive Solution where
  | full (n e : ℕ)
  | runs (p : Pattern)
  deriving Repr, DecidableEq

def Solution.expand : Solution → HF
  | .full n e => fullSequence n e
  | .runs p => p.expand

def singletons (l : ℕ) : List Solution :=
  if l = 1 then [.runs ⟨[1],0,0⟩]
  else (fullPairs l).map fun p ↦ .full p.1 p.2

theorem singletons_nodup (l : ℕ) :
    ((singletons l).map Solution.expand).Nodup := by
  unfold singletons
  split
  · simp
  rw [List.map_map]
  exact fullPairs_distinct l

theorem singletons_mem (H : HF) (l : ℕ) :
    H ∈ (singletons l).map Solution.expand ↔ Fits l (.chain 1) H := by
  constructor
  · unfold singletons
    split
    · rename_i h
      simp only [List.map_cons,List.map_nil,List.mem_singleton]
      rintro rfl
      exact fits_of Row.field h.symm rfl
    rw [List.map_map]
    intro h
    obtain ⟨⟨n,e⟩,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨hn,he,hl⟩ := (mem_fullPairs _ _ _).mp he
    exact fits_of (Row.f1 n e hn he) ((full_length _ _).trans hl) rfl
  rintro ⟨r,rfl,h⟩
  cases r <;> simp [Row.orderShape] at h
  case field => decide
  case f1 n e hn he =>
    rw [full_length,singletons,if_neg (by have := pascal_bound n he; omega),List.map_map]
    exact List.mem_map.mpr ⟨(n,e),(mem_fullPairs _ _ _).mpr ⟨hn,he,rfl⟩,rfl⟩
  case f4long => split at h <;> contradiction
  all_goals omega

private instance allowedDec (l : ℕ) (d : OrderShape) :
    Decidable (OrderShape.allowed l d) := by
  cases d <;> simp only [OrderShape.allowed] <;> infer_instance

def solutions (l : ℕ) (d : OrderShape) : List Solution :=
  if d = .chain 1 then singletons l
  else if OrderShape.allowed l d then (ordinary l d).map Solution.runs
  else []

theorem solutions_nodup (l : ℕ) (d : OrderShape) :
    ((solutions l d).map Solution.expand).Nodup := by
  unfold solutions
  split
  · exact singletons_nodup _
  split
  · rw [List.map_map]
    exact ordinary_nodup (by assumption) (by assumption)
  simp

theorem solutions_mem (H : HF) (l : ℕ) (d : OrderShape) :
    H ∈ (solutions l d).map Solution.expand ↔ Fits l d H := by
  unfold solutions
  split
  · subst d
    exact singletons_mem H l
  rename_i hd
  split
  · rename_i ha
    rw [List.map_map]
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact ordinary_fits ha hd hp
    rintro ⟨r,rfl,rfl⟩
    exact ordinary_complete r hd
  rename_i ha
  simp only [List.map_nil,List.not_mem_nil,false_iff]
  exact fun h ↦ ha h.allowed

end FiniteHilbert.Inverse
