import FiniteHilbert.LongPowerRule
import FiniteHilbert.SmallMinorRule

/-! Either short list determines the entire profile. -/
namespace FiniteHilbert.PencilIndex

variable {n i j k m : ℕ} {f g p q : ℕ → ℕ}

theorem MinimumPair.short_values (h : MinimumPair n f g) (hp : MinimumPair n p q)
    (hm : f n = p n) :
    (∀ i ≤ n, f i = p i) ↔ (∀ b, 1 ≤ b → 2*b ≤ f n → f (n-b) = p (n-b)) := by
  refine ⟨fun he b _ _ ↦ he _ (Nat.sub_le _ _),fun he ↦ ?_⟩
  have hu (i) (hi : i ≤ n) (hc : 2*(n-i) ≤ f n) : f i = p i := by
    rcases hi.eq_or_lt with h'|h'
    · rwa [h']
    simpa only [Nat.sub_sub_self hi] using he (n-i) (by omega) hc
  intro i hi
  exact le_antisymm (h.small_le hp (fun _ hj hc ↦ (hu _ hj (hm.symm ▸ hc)).le) i hi)
    (hp.small_le h (fun _ hj hc ↦ (hu _ hj hc).ge) i hi)

theorem MinimumPair.short_powers (h : MinimumPair n f g) (hp : MinimumPair n p q)
    (hm : f n = p n) :
    (∀ i ≤ n, f i = p i) ↔ (∀ j, 1 ≤ j → 2*j ≤ f n → g j = q j) := by
  constructor
  · intro he j hj hc
    have hl : j ≤ n := by have := h.bound n le_rfl; omega
    exact le_antisymm ((h.le_iff hp).mp (fun _ hi ↦ (he _ hi).le) j hl)
      ((hp.le_iff h).mp (fun _ hi ↦ (he _ hi).ge) j hl)
  intro he i hi
  have hq := h.long_power_le hp hm.le (fun j hj hc ↦ (he j hj hc).le)
  have hg := hp.long_power_le h hm.ge (fun j hj hc ↦ (he j hj (hm.symm ▸ hc)).ge)
  rw [h.inverse hi,hp.inverse hi,funext (fun j ↦ le_antisymm (hq j) (hg j))]

end FiniteHilbert.PencilIndex
