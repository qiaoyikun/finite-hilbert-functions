import FiniteHilbert.PencilDeterminants
import FiniteHilbert.ProfileSupport

/-! Choose one position for each distinct root of a valid list. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}

def Positions (L : Blocks ℂ) (u : Vec n) (ι : ℂ → Fin n) : Prop :=
  ∀ z ∈ L, u (ι z.1) = z.1

theorem mem_zero (hl : valid L) {z : ℂ × ℕ} (hz : z ∈ L) : product L z.1 (-1) = 0 := by
  have hn := hl z hz
  unfold product
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨z,hz,by simp [zero_pow hn.ne']⟩

theorem indexed (hl : valid L) (hu : Roots L u) {z : ℂ × ℕ} (hz : z ∈ L) :
    ∃ i, u i = z.1 := by
  have he := mem_zero hl hz
  rw [hu] at he
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp he
  exact ⟨i,by simpa [← sub_eq_add_neg,eq_comm,sub_eq_zero] using hi⟩

theorem positions (hn : 0 < n) (hl : valid L) (hu : Roots L u) :
    ∃ ι, Positions L u ι := by
  have he (a : ℂ) : ∃ i, (∃ z ∈ L, z.1 = a) → u i = a := by
    by_cases ht : ∃ z ∈ L, z.1 = a
    · obtain ⟨z,hz,rfl⟩ := ht
      obtain ⟨i,hi⟩ := indexed hl hu hz
      exact ⟨i,fun _ ↦ hi⟩
    exact ⟨⟨0,hn⟩,fun h ↦ (ht h).elim⟩
  choose ι hi using he
  exact ⟨ι,fun z hz ↦ hi _ ⟨z,hz,rfl⟩⟩

end FiniteHilbert.Segre.Collision
