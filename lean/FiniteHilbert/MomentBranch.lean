import FiniteHilbert.MomentTests

/-! Branch on a vanishing condition at each root. Discard a branch only when empty. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

variable [DecidableEq K]
variable {M : Array K} {a c : ℕ → Array K}

/-- Store the bounded prefix as data. A curried function can rebuild it on every lookup. -/
structure Cached (α : Type*) where
  entries : Array α
  rest : ℕ → α

def Cached.read {α : Type*} (c : Cached α) (j : ℕ) : α :=
  match c.entries[j]? with
  | some b => b
  | none => c.rest j

instance {α : Type*} : CoeFun (Cached α) (fun _ ↦ ℕ → α) := ⟨Cached.read⟩

def memo {α : Type*} (n : ℕ) (f : ℕ → α) : Cached α :=
  ⟨Array.ofFn fun j : Fin (n+1) ↦ f j,f⟩

theorem memo_eq {α : Type*} (n : ℕ) (f : ℕ → α) : (memo n f).read = f := by
  funext i
  simp only [Cached.read,memo,Array.getElem?_ofFn]
  by_cases hi : i < n+1 <;> simp [hi]

/-- The first continuation is selected where the test value is zero. -/
def System.branch (S : System d K) (M A : Array K)
    (f g : Array K → Cached (Array K)) : Cached (Array K) :=
  let E := S.zeroMask A
  let U := S.mul M E
  let V := minus d M U
  if S.allZero U then g V
  else if S.allZero V then f U
  else
    let a := f U
    let b := g V
    memo d fun j ↦ plus d (b j) (S.mul E (minus d (a j) (b j)))

open scoped Classical in
theorem Represents.branch (h : Represents φ S u) (i : Fin d)
    (hm : val d φ (u i) M ≠ 0) (A : Array K) (f g : Array K → Cached (Array K))
    (j : ℕ) :
    val d φ (u i) (S.branch M A f g j) =
      if val d φ (u i) A = 0 then val d φ (u i) (f (S.mul M (S.zeroMask A)) j)
      else val d φ (u i) (g (minus d M (S.mul M (S.zeroMask A))) j) := by
  simp only [System.branch]
  split
  · rename_i h0
    have he := (h.allZero _).mp h0 i
    rw [h.mul,h.zeroMask] at he
    split
    · rename_i hv
      simp [hv,hm] at he
    · rfl
  split
  · rename_i h0
    have he := (h.allZero _).mp h0 i
    rw [val_minus,h.mul,h.zeroMask] at he
    split
    · rfl
    · rename_i hv
      simp [hv,hm] at he
  rw [memo_eq,val_plus,h.mul,h.zeroMask,val_minus]
  split <;> ring

end FiniteHilbert.Moments
