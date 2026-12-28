import FiniteHilbert.MinorReadout

/-! Read one nonzero generator without choosing a chart for its roots. -/
open HilbertModality Module
namespace FiniteHilbert.SymSq.Minors

variable {n r k : ℕ} {R : Type*} [CommRing R] [DecidableEq R]

def select (f : Fin r × Fin r → Fin (k+1) → R) : Fin (k+1) → R :=
  (((indices r).map f).find? (fun x ↦ decide (x ≠ 0))).getD 0

theorem select_mem {f : Fin r × Fin r → Fin (k+1) → R}
    (hn : ∃ p, f p ≠ 0) : ∃ p, select f = f p ∧ f p ≠ 0 := by
  unfold select
  cases h : ((indices r).map f).find? (fun x ↦ decide (x ≠ 0)) with
  | none =>
    obtain ⟨p,hp⟩ := hn
    have he := List.find?_eq_none.mp h (f p) (List.mem_map.mpr ⟨p,by cases p; simp [indices],rfl⟩)
    exact (he (decide_eq_true hp)).elim
  | some x =>
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    exact ⟨p,rfl,by simpa using List.find?_some h⟩

theorem select_spec (φ : R →+* ℂ) (hi : Function.Injective φ)
    {A : Projection n 2} {J : Fin r → Fin k → Fin n} (hj : Complete J)
    {t : Fin k → ℂ} (ht : Function.Injective t)
    (f : Fin r × Fin r → Fin (k+1) → R)
    (hf : ∀ p i, φ (f p i) = probe t (coord A J p) i) (hw : width A k ≠ 0) :
    ∃ F ∈ system A k, F ≠ 0 ∧ ColumnRank.extend φ (select f) = probe t F := by
  have he (p) : ColumnRank.extend φ (f p) = probe t (coord A J p) := funext (hf p)
  obtain ⟨q,hq⟩ := exists_nonzero hj hw
  have hne : f q ≠ 0 := by
    intro h
    apply hq
    apply probe_zero ht (mem A _ _)
    change probe t (coord A J q) = 0
    rw [← he,h]
    funext i
    exact map_zero φ
  obtain ⟨p,hp,hn⟩ := select_mem ⟨q,hne⟩
  refine ⟨coord A J p,mem A _ _,?_,by rw [hp,he]⟩
  intro h
  apply hn
  funext i
  apply hi
  rw [hf,h,map_zero]
  exact (map_zero φ).symm

end FiniteHilbert.SymSq.Minors
