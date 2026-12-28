import FiniteHilbert.OrderMarks

/-! Add each auxiliary point with multiplicity d+1. They need not be
distinct. A projectivity preserves the original part of the list. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}
variable {ι : Type} {r : ℕ} {p : ι → ℂ}

abbrev Enlargement (d : ℕ) (ι : Type) (r : ℕ) :=
  (Fin d ⊕ (ι × Fin (d+1))) ≃ Fin r

variable (e : Enlargement d ι r)

def enlarge (e : Enlargement d ι r) (u : Vec d) (p : ι → ℂ) : Vec r :=
  Sum.elim u (fun q ↦ p q.1) ∘ e.symm

@[simp] theorem enlarge_left (u : Vec d) (p : ι → ℂ) (i : Fin d) :
    enlarge e u p (e (.inl i)) = u i := by simp [enlarge]

@[simp] theorem enlarge_right (u : Vec d) (p : ι → ℂ) (t : ι) (j : Fin (d+1)) :
    enlarge e u p (e (.inr (t,j))) = p t := by simp [enlarge]

theorem original_mult (h : ∀ t i, p t ≠ u i) (i : Fin d) :
    mult (enlarge e u p) (e (.inl i)) = mult u i := by
  symm
  apply Finset.card_bij (fun j _ ↦ e (.inl j))
  · intro j hj
    simpa only [mem_block,enlarge_left] using hj
  · exact fun _ _ _ _ he ↦ Sum.inl.inj (e.injective he)
  intro j hj
  obtain ⟨j,rfl⟩ := e.surjective j
  rcases j with j|⟨t,l⟩
  · exact ⟨j,by simpa only [mem_block,enlarge_left] using hj,rfl⟩
  exact (h t i (by simpa only [mem_block,enlarge_left,enlarge_right] using hj)).elim

theorem extra_mult (u : Vec d) (p : ι → ℂ) (t : ι) (l : Fin (d+1)) :
    d < mult (enlarge e u p) (e (.inr (t,l))) := by
  suffices (Finset.univ : Finset (Fin (d+1))).card ≤
      (block (enlarge e u p) (e (.inr (t,l)))).card by
    simpa [mult] using this
  apply Finset.card_le_card_of_injOn (fun j ↦ e (.inr (t,j)))
  · intro j _
    simp only [mem_block,enlarge_right]
  intro a _ b _ he
  exact congrArg Prod.snd (Sum.inr.inj (e.injective he))

theorem restrict_perm (h : ∀ t i, p t ≠ u i) (M : Change (enlarge e u p) σ) :
    ∃ π : Equiv.Perm (Fin d), ∀ i, M.perm (e (.inl i)) = e (.inl (π i)) := by
  have hm (i : Fin d) : ∃ j, M.perm (e (.inl i)) = e (.inl j) := by
    have hl := M.weight (e (.inl i))
    rw [original_mult e h] at hl
    obtain ⟨j,hj⟩ := e.surjective (M.perm (e (.inl i)))
    rw [← hj] at hl
    rcases j with j|⟨t,l⟩
    · exact ⟨j,hj.symm⟩
    exact ((extra_mult e u p t l).not_ge (hl.trans_le (mult_le u i))).elim
  choose f hf using hm
  have hi : Function.Injective f := by
    intro a b he
    exact Sum.inl.inj (e.injective (M.perm.injective (by rw [hf,hf,he])))
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,hf⟩

end FiniteHilbert.BinaryForms.Ordered
