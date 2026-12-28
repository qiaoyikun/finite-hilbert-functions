import FiniteHilbert.MomentResolvent
import FiniteHilbert.TraceRead

/-! The trace table for all the marked classes of a binary form. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {d n k j t : ℕ} {u v : Fin d → ℂ} {z : ℂ} {i : Fin d}

theorem signal_coeff (u : Fin d → ℂ) (i : Fin d) (j : Fin (d+1)) :
    (signal u i).coeff j = Marked.vector u i j := by
  rw [signal,Dense.expand_coeff,if_pos (Nat.le_of_lt_succ j.isLt)]
  rfl

def weight (u : Fin d → ℂ) : ℕ → Fin d → ℂ
  | 0 => fun _ ↦ 1
  | j+1 => fun i ↦ (signal u i).coeff j

def traces (u : Fin d → ℂ) (t k j : ℕ) := mixed (sample u t) (weight u j) k

def packet (u : Fin d → ℂ) (t : ℕ) : Grid ℂ :=
  let q := rootsAt u t
  pack d q.natDegree q.coeff (traces u t)

theorem value_packet (u : Fin d → ℂ) (t : ℕ) (z : ℂ) :
    value (packet u t) z = 0 ↔ ∃ i, sample u t i = z := by
  rw [packet,value_pack,rootsAt_zero]

theorem atRoot_packet (u : Fin d → ℂ) (t : ℕ) (z : ℂ) (hj : j ≤ d) :
    atRoot (packet u t) z j =
      contract (rootsAt u t).natDegree (rootsAt u t).coeff (mixed (sample u t) (weight u j)) z :=
  atRoot_pack z hj

def Separates (u : Fin d → ℂ) (t : ℕ) :=
  Set.InjOn (eval (t : ℂ)) (signals u : Set ℂ[X])

theorem rootsAt_degree (u : Fin d → ℂ) (t : ℕ) :
    (rootsAt u t).natDegree = distinct (sample u t) := distinctProduct_degree _

theorem packet_column (ht : Separates u t) (i : Fin d) (hj : j ≤ d) :
    let B := packet u t
    let z := sample u t i
    atRoot B z 0 ≠ 0 ∧ atRoot B z j / atRoot B z 0 = weight u j i := by
  have hd : 0 < (rootsAt u t).natDegree := by
    rw [rootsAt_degree,distinct]
    exact Finset.card_pos.mpr ⟨sample u t i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hx : ∀ j, (rootsAt u t).eval (sample u t j) = 0 := fun j ↦
    rootsAt_zero.mpr ⟨j,rfl⟩
  have hv : ∀ l, sample u t l = sample u t i → weight u j l = weight u j i := by
    intro l he
    have hs := ht (mem_signals.mpr ⟨l,rfl⟩) (mem_signals.mpr ⟨i,rfl⟩) he
    cases j <;> simp [weight,hs]
  dsimp only
  rw [atRoot_packet _ _ _ (Nat.zero_le d),atRoot_packet _ _ _ hj]
  exact contract_recover hd (distinctProduct_separable _) hx hv


theorem packet_read (ht : Separates u t) (i : Fin d) :
    readVector d (packet u t) (sample u t i) = Marked.vector u i := by
  funext j
  rw [readVector,← signal_coeff]
  split
  · rename_i hj
    exact (packet_column ht i (Nat.succ_le_of_lt hj)).2
  rename_i hj
  exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (signal_degree u i)
    (by have := i.isLt; omega))).symm

theorem packet_root (ht : Separates u t) (hz : value (packet u t) z = 0) :
    atRoot (packet u t) z 0 ≠ 0 ∧
      ∃ i, readVector d (packet u t) z = Marked.vector u i ∧ sample u t i = z := by
  obtain ⟨i,rfl⟩ := (value_packet _ _ _).mp hz
  exact ⟨(packet_column ht i (Nat.zero_le _)).1,i,packet_read ht i,rfl⟩

end FiniteHilbert.Moments
