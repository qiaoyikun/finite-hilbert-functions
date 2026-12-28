import FiniteHilbert.MarkedPieces

/-! Split the equation successively, starting with simple marked points. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable [DecidableEq K]

def peel (d : ℕ) (B : Grid K) : ℕ → Array K × List (Array K)
  | 0 => (save (height B) (entry B 0),[])
  | m+1 =>
    let r := peel d B m
    let q := save (height B) (numerator B (d-m))
    let f := cut (height B) (get r.1) (get q)
    (f.1,r.2 ++ [f.2])

omit [DecidableEq K] in
theorem packet_input (hb : send φ B = packet u t) :
    Reads φ (height B) (entry B 0) (rootsAt u t) := by
  have he : height B = (rootsAt u t).natDegree := by
    have he := congrArg height hb
    rw [packet,height_pack] at he
    simpa only [height,send,List.length_map] using he
  rw [he]
  refine ⟨le_rfl,fun j hj ↦ ?_⟩
  rw [entry_map,hb,packet,entry_pack _ _ hj]

theorem peel_spec (ht : Separates u t) (hb : send φ B = packet u t) (m : ℕ) :
    let r := peel d B m
    r.2.length = m ∧
      Reads φ (height B) (get r.1) (distinctProduct (later u t m)) ∧
      ∀ j < m, Reads φ (height B) (get (r.2.getD j #[])) (distinctProduct (level u t (j+1))) := by
  induction m with
  | zero =>
    refine ⟨rfl,?_,by simp⟩
    rw [later_zero]
    exact (packet_input hb).save
  | succ m ih =>
    obtain ⟨hl,hr,hf⟩ := ih
    have he := reads_numerator φ B (d-m)
    rw [hb] at he
    have hc := hr.cut he.save
    dsimp only at hc
    obtain ⟨h₁,h₂⟩ := split_pieces ht m
    rw [h₁,h₂] at hc
    simp only [peel,List.length_append,List.length_cons,List.length_nil,hl]
    refine ⟨trivial,hc.1,fun j hj ↦ ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
    · subst j
      rw [List.getD_append_right _ _ _ _ hl.le,hl,Nat.sub_self,List.getD_cons_zero]
      exact hc.2
    rw [List.getD_append _ _ _ _ (hl.symm ▸ h)]
    exact hf _ h

end FiniteHilbert.Moments
