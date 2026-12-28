import FiniteHilbert.ShearIncrease

/-!
# Separating shifted diagrams by opposite flags

Fix a substitution with zero constant terms. For each i there is a
nonzero linear form on X_i,...,X_{n-1} whose image has linear part
in X_0,...,X_i. This is one homogeneous linear equation fewer than
the number of unknowns. No common basis or generic choices are needed.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

variable {n : ℕ} {P Q U : Word n → Prop} {p q : Poly n}

def Supported (p : Poly n) (P : Word n → Prop) : Prop :=
  ∀ m ∈ p.support, P m.toMultiset

theorem Supported.mul (hp : Supported p P) (hq : Supported q Q)
    (h : ∀ u v, P u → Q v → U (u+v)) : Supported (p*q) U := by
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q ha)
  rw [Finsupp.toMultiset_add]
  exact h _ _ (hp b hb) (hq c hc)

theorem Supported.mono (hp : Supported p P) (h : ∀ u, P u → Q u) : Supported p Q :=
  fun _ ha ↦ h _ (hp _ ha)

theorem Supported.smul (hp : Supported p P) (c : ℂ) : Supported (c • p) P :=
  fun _ ha ↦ hp _ (MvPolynomial.support_smul ha)

theorem supported_sum {ι : Type*} {s : Finset ι} {f : ι → Poly n}
    (h : ∀ i ∈ s, Supported (f i) P) : Supported (∑ i ∈ s, f i) P := by
  intro a ha
  obtain ⟨i,hi,hb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
  exact h i hi _ hb

theorem supported_mon {w : Word n} (hp : P w) : Supported (mon w) P := by
  intro m hm
  simp only [mon,MvPolynomial.support_monomial,one_ne_zero,if_false,Finset.mem_singleton] at hm
  rwa [hm,Multiset.toFinsupp_toMultiset]

theorem Supported.coeff {w : Word n} (hp : Supported p P)
    (hc : MvPolynomial.coeff w.toFinsupp p ≠ 0) : P w := by
  simpa only [Multiset.toFinsupp_toMultiset] using hp _ (MvPolynomial.mem_support_iff.mpr hc)

def Positive (g : Poly n →ₐ[ℂ] Poly n) : Prop :=
  ∀ i, Supported (g (MvPolynomial.X i)) (fun w ↦ 0 < w.card)

variable {g : Poly n →ₐ[ℂ] Poly n}

theorem Positive.degree (hg : Positive g) (w : Word n) :
    Supported (g (mon w)) (fun v ↦ w.card ≤ v.card) := by
  induction w using Multiset.induction_on with
  | empty => exact fun _ _ ↦ Nat.zero_le _
  | cons i w ih =>
    rw [← Multiset.singleton_add,mon_add,mon_letter,map_mul]
    refine (hg i).mul ih ?_
    intro u v hu hv
    rw [Multiset.card_add,Multiset.card_singleton,Multiset.card_add]
    exact Nat.add_le_add hu hv

namespace Flags

abbrev Coeff (i : Fin n) := ↥(Finset.Ici i) → ℂ

def form (i : Fin n) : Coeff i →ₗ[ℂ] Poly n where
  toFun c := ∑ j : ↥(Finset.Ici i), c j • mon {j.val}
  map_add' c d := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem form_coeff (i : Fin n) (c : Coeff i) (j : ↥(Finset.Ici i)) :
    MvPolynomial.coeff ({j.val} : Word n).toFinsupp (form i c) = c j := by
  change MvPolynomial.coeff _ (∑ k : ↥(Finset.Ici i), c k • mon {k.val}) = _
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [mon]
  intro k _ hk
  have hn : k.val ≠ j.val := fun h ↦ hk (Subtype.ext h)
  simp only [mon,MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,
    Multiset.toFinsupp.injective.eq_iff,Multiset.singleton_inj,if_neg hn,smul_zero]

def project (i : Fin n) : Poly n →ₗ[ℂ] (↥(Finset.Ioi i) → ℂ) :=
  LinearMap.pi fun j ↦ MvPolynomial.lcoeff ℂ ({j.val} : Word n).toFinsupp

theorem choose_form (hg : Positive g) (i : Fin n) :
    ∃ p : Poly n, p ≠ 0 ∧
      Supported p (fun w ↦ ∃ j, i ≤ j ∧ w = {j}) ∧
      Supported (g p) (fun w ↦ 1 < w.card ∨ ∃ j, j ≤ i ∧ w = {j}) := by
  let f := (project i).comp (g.toLinearMap.comp (form i))
  have hk : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_fintype_fun_eq_card,finrank_fintype_fun_eq_card,Fintype.card_coe,
      Fintype.card_coe,Fin.card_Ici,Fin.card_Ioi]
    omega
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨form i c,?_,?_,?_⟩
  · intro he
    apply hn
    funext j
    rw [← form_coeff i c j,he,MvPolynomial.coeff_zero]
    rfl
  · exact supported_sum (s := Finset.univ) fun j _ ↦
      (supported_mon ⟨j.val,Finset.mem_Ici.mp j.property,rfl⟩).smul (c j)
  have hp : Supported (g (form i c)) (fun w ↦ 0 < w.card) := by
    change Supported (g (∑ j : ↥(Finset.Ici i), c j • mon {j.val})) _
    simp only [map_sum,map_smul,mon_letter]
    exact supported_sum fun j _ ↦ (hg j.val).smul _
  intro a ha
  by_cases hs : 1 < a.toMultiset.card
  · exact .inl hs
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp
    (show a.toMultiset.card = 1 by have := hp a ha; omega)
  refine .inr ⟨j,le_of_not_gt fun hij ↦ ?_,hj⟩
  have he : MvPolynomial.coeff ({j} : Word n).toFinsupp (g (form i c)) = 0 :=
    congrFun (LinearMap.mem_ker.mp hc) ⟨j,Finset.mem_Ioi.mpr hij⟩
  rw [← hj,Finsupp.toMultiset_toFinsupp] at he
  exact (MvPolynomial.mem_support_iff.mp ha) he

end Flags
end FiniteHilbert.Monomial
