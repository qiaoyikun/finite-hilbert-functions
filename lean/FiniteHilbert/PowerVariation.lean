import FiniteHilbert.DerivationDimension
import HilbertModality.Stretched

/-!
# Variation of the generators of a commutative nilpotent algebra

The table W records products of the chosen generators. It need not be a
monomial quotient. Constant monomials act by the identity, without adding
a unit to the underlying vector space.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Variation
open OrbitParam

abbrev Powers (n : ℕ) := Fin n → ℕ
abbrev Images (n d : ℕ) := Fin n → Vec d

variable {n d : ℕ} {β : Law d} {W : Powers n → Vec d} {m k : Powers n}

def gen (i : Fin n) : Powers n := Pi.single i 1
def degree (p : Powers n) := ∑ i, p i

theorem degree_add (m k : Powers n) : degree (m+k) = degree m + degree k := by
  simp [degree,Finset.sum_add_distrib]

theorem degree_gen (i : Fin n) : degree (gen i) = 1 := by
  simp [degree,gen,Pi.single_apply]

theorem degree_pos (hm : m ≠ 0) : 0 < degree m := by
  by_contra! h
  apply hm
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Nat.zero_le (m i))).mp
    (Nat.eq_zero_of_le_zero h) i (Finset.mem_univ i)

theorem gen_le (i : Fin n) (h : m i ≠ 0) : gen i ≤ m := by
  intro j
  by_cases he : j = i
  · subst j; simpa [gen] using Nat.one_le_iff_ne_zero.mpr h
  simp [gen,Pi.single_apply,he]

theorem induction {P : Powers n → Prop} (hm : m ≠ 0)
    (hg : ∀ i, P (gen i))
    (hs : ∀ i k, k ≠ 0 → P k → P (gen i+k)) : P m := by
  suffices ∀ l, ∀ w : Powers n, degree w < l → w ≠ 0 → P w from this _ m (lt_add_one _) hm
  intro l
  induction l with
  | zero => intro w hw; omega
  | succ l ih =>
    intro w hw hw'
    have hex : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hw' (funext h)
    obtain ⟨i,hi⟩ := hex
    obtain ⟨k,rfl⟩ := exists_add_of_le (gen_le i hi)
    rw [degree_add,degree_gen] at hw
    by_cases hk : k = 0
    · rw [hk,add_zero]; exact hg i
    exact hs i k hk (ih k (by omega) hk)

structure Table (β : Law d) (W : Powers n → Vec d) : Prop where
  comm : ∀ x y, β x y = β y x
  assoc : ∀ x y z, β (β x y) z = β x (β y z)
  mul : ∀ {m k}, m ≠ 0 → k ≠ 0 → β (W m) (W k) = W (m+k)

def act (β : Law d) (W : Powers n → Vec d) (m : Powers n) : Endom d :=
  if m = 0 then LinearMap.id else β (W m)

def vary (β : Law d) (W : Powers n → Vec d) (m : Powers n) :
    Images n d →ₗ[ℂ] Vec d :=
  ∑ i, (m i : ℂ) • (act β W (m-gen i)).comp (LinearMap.proj i)

theorem vary_apply (β : Law d) (W : Powers n → Vec d) (u : Images n d) (m : Powers n) :
    vary β W m u = ∑ i, (m i : ℂ) • act β W (m-gen i) (u i) := by
  simp only [vary,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem vary_gen (β : Law d) (W : Powers n → Vec d) (u : Images n d) (i : Fin n) :
    vary β W (gen i) u = u i := by
  rw [vary_apply,Fintype.sum_eq_single i]
  · rw [show gen i - gen i = 0 by funext j; simp]
    simp [gen,act]
  intro j hj
  simp [gen,Pi.single_apply,hj]

theorem gen_ne (i : Fin n) : gen i ≠ 0 := by
  intro hi
  have := degree_gen i
  simp [hi,degree] at this

def images (W : Powers n → Vec d) : Endom d →ₗ[ℂ] Images n d :=
  LinearMap.pi fun i ↦ (LinearMap.id : Endom d →ₗ[ℂ] Endom d).flip (W (gen i))

namespace Table
variable (h : Table β W)
include h

theorem act_mul (hm : m ≠ 0) (k : Powers n) (v : Vec d) :
    β (W m) (act β W k v) = act β W (m+k) v := by
  have hmk : m+k ≠ 0 := fun he ↦ hm (add_eq_zero.mp he).1
  rw [act,act,if_neg hmk]
  split
  · subst k; rw [add_zero]; rfl
  · rename_i hk
    rw [← h.assoc,h.mul hm hk]

theorem term (hm : m ≠ 0) (k : Powers n) (i : Fin n) (v : Vec d) :
    β (W m) ((k i : ℂ) • act β W (k-gen i) v) =
      (k i : ℂ) • act β W (m+k-gen i) v := by
  by_cases hi : k i = 0
  · simp [hi]
  have he : m+k-gen i = m+(k-gen i) := by
    funext j
    exact Nat.add_sub_assoc (gen_le i hi j) _
  rw [map_smul,h.act_mul hm,he]

theorem product (hm : m ≠ 0) (hk : k ≠ 0) (u : Images n d) :
    vary β W (m+k) u = β (vary β W m u) (W k) + β (W m) (vary β W k u) := by
  rw [h.comm _ (W k)]
  simp only [vary_apply,map_sum,h.term hm,h.term hk,Pi.add_apply,Nat.cast_add,
    add_smul,Finset.sum_add_distrib,add_comm k m]

theorem on_words {D : Endom d} (hd : D ∈ lawDerivations β) (hm : m ≠ 0) :
    D (W m) = vary β W m (images W D) := by
  refine Variation.induction (P := fun v ↦ D (W v) = vary β W v (images W D)) hm ?_ ?_
  · intro i; rw [vary_gen]; rfl
  · intro i k hk ih
    rw [← h.mul (gen_ne i) hk,(mem_lawDerivations _ _).mp hd,ih,
      h.product (gen_ne i) hk,vary_gen]
    rfl

theorem filtration (u : Images n d) {t : ℕ} (ht : t < degree m) :
    W m ∈ powerFromOne β t ∧ vary β W m u ∈ powerFromOne β t := by
  induction t generalizing m with
  | zero => exact ⟨Submodule.mem_top,Submodule.mem_top⟩
  | succ t ih =>
    have hex : ∃ i, m i ≠ 0 := by
      by_contra! hn
      have hh : m = 0 := funext hn
      simp [hh,degree] at ht
    obtain ⟨i,hi⟩ := hex
    obtain ⟨k,rfl⟩ := exists_add_of_le (gen_le i hi)
    rw [degree_add,degree_gen] at ht
    have hk : k ≠ 0 := by
      intro hz
      rw [hz,show degree (0 : Powers n) = 0 by simp [degree]] at ht
      omega
    obtain ⟨hw,hv⟩ := ih (m := k) (by omega)
    rw [← h.mul (gen_ne i) hk,h.product (gen_ne i) hk]
    exact ⟨law_mul_mem _ hw,Submodule.add_mem _ (law_mul_mem _ hw) (law_mul_mem _ hv)⟩

theorem stop {e : ℕ} (he : powerFromOne β e = ⊥) (u : Images n d) (hm : e < degree m) :
    W m = 0 ∧ vary β W m u = 0 := by
  simpa only [he,Submodule.mem_bot] using h.filtration u hm

end Table
end FiniteHilbert.Variation
