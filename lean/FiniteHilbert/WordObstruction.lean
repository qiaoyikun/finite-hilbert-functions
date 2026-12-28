import FiniteHilbert.WordVariation

/-!
# The coefficients on forbidden replacements vanish individually

Suppose xᵢt is omitted while ut is standard. Then xᵢ does not divide u.
A second contribution at the same output would imply v xᵢ = u xⱼ.
The missing factor forces i = j and then u = v.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial.Table

variable {n e d : ℕ} {β : Law d} (T : Table n e β)

theorem omitted {w : Word n} (hw : w ∉ T.diagram) : T.mark w = 0 :=
  T.mark_zero fun ⟨i,hi⟩ ↦ hw (hi ▸ T.label_mem i)

theorem allowed_zero {i : Fin n} {j : Fin d} (h : ¬ obstructs T.diagram i (T.label j))
    {w : Word n} (hw : w ∉ T.diagram) : T.variation (i,j) w = 0 := by
  by_cases hi : i ∈ w
  · have hm : T.label j + w.erase i ∉ T.diagram := by
      intro hh
      apply h
      exact ⟨w.erase i,T.down hh,by rwa [Multiset.singleton_add,Multiset.cons_erase hi],hh⟩
    rw [variation]
    exact (congrArg (fun v ↦ ((w.count i : ℕ) : ℂ) • v) (T.omitted hm)).trans (smul_zero _)
  simp [variation,Multiset.count_eq_zero.mpr hi]

theorem isolate {i : Fin n} {j : Fin d} {t : Word n}
    (hn : {i} + t ∉ T.diagram) (hs : T.label j + t ∈ T.diagram)
    {a : Fin n} {b : Fin d} (ha : a ∈ {i} + t)
    (he : T.label b + ({i} + t : Word n).erase a = T.label j + t) :
    (a,b) = (i,j) := by
  have hi : i ∉ T.label j := by
    intro h
    apply hn
    have eq : T.label j + t = (T.label j).erase i + ({i}+t) := by
      rw [← add_assoc,add_comm _ ({i} : Word n),Multiset.singleton_add,Multiset.cons_erase h]
    exact T.down (eq ▸ hs)
  have eh : T.label b + {i} = T.label j + {a} := by
    apply add_right_cancel (b := t)
    rw [add_assoc,add_assoc,add_left_comm (T.label j),← he,add_left_comm ({a} : Word n),
      Multiset.singleton_add a,Multiset.cons_erase ha]
  have hm : i ∈ T.label b + {i} := Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))
  rw [eh,Multiset.mem_add,Multiset.mem_singleton] at hm
  obtain rfl := hm.resolve_left hi
  exact Prod.ext rfl (T.injective (add_right_cancel eh))

theorem variation_coord {i : Fin n} {j k : Fin d} {t : Word n}
    (hn : {i} + t ∉ T.diagram) (he : T.label j + t = T.label k)
    {p : Fin n × Fin d} (hp : p ≠ (i,j)) :
    T.variation p ({i}+t) k = 0 := by
  rcases p with ⟨a,b⟩
  by_cases ha : a ∈ {i}+t
  · have hne : T.label b + ({i}+t : Word n).erase a ≠ T.label k :=
      fun eq ↦ hp (T.isolate hn (he.symm ▸ T.label_mem k) ha (eq.trans he.symm))
    simp only [variation,Pi.smul_apply,mark,if_neg hne,smul_zero]
  simp only [variation,Multiset.count_eq_zero.mpr ha,Nat.cast_zero,zero_smul,Pi.zero_apply]

theorem forced {i : Fin n} {j : Fin d}
    (h : obstructs T.diagram i (T.label j)) (D : lawDerivations β) :
    T.images D (i,j) = 0 := by
  obtain ⟨t,_,hn,hs⟩ := h
  obtain ⟨k,hk⟩ := ((T.mem_diagram _).mp hs).resolve_left
    (fun he ↦ T.ne_zero j (add_eq_zero.mp he).1)
  have hz := congrFun (T.on_words D ({i}+t)) k
  rw [T.omitted hn,map_zero,Pi.zero_apply,differentiate,Finset.sum_apply,
    Finset.sum_eq_single_of_mem (i,j) (Finset.mem_univ _)] at hz
  · have hi : 0 < ({i}+t : Word n).count i := by
      rw [Multiset.singleton_add,Multiset.count_cons_self]
      omega
    have hc : ((({i}+t : Word n).count i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    rw [Pi.smul_apply,smul_eq_mul] at hz
    apply (mul_eq_zero.mp hz.symm).resolve_right
    change ((({i}+t : Word n).count i : ℕ) : ℂ) • T.mark (T.label j + ({i}+t : Word n).erase i) k ≠ 0
    rwa [Multiset.erase_add_left_pos _ (Multiset.mem_singleton.mpr rfl),Multiset.erase_singleton,
      zero_add,← hk,T.mark_label,show basisVector k k = 1 by simp [basisVector],smul_eq_mul,mul_one]
  intro p _ hp
  rw [Pi.smul_apply,T.variation_coord hn hk.symm hp,smul_zero]

end FiniteHilbert.Monomial.Table
