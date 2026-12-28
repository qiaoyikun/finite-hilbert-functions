import FiniteHilbert.Classes
import Mathlib.Data.FinEnum

/-!
# Integer multiplication tables for radical laws

A sparse entry is a formal sum of integer multiples of named basis vectors.
The enumeration is part of the algorithm. The property of representing an
unmarked class allows an arbitrary change of radical coordinates.
-/

open HilbertModality
namespace FiniteHilbert

structure IntegralTable where
  rank : ℕ
  mul : Fin rank → Fin rank → List (ℤ × Fin rank)

namespace IntegralTable

variable {ι κ : Type} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

abbrev Entry (ι : Type) := List (ℤ × ι)

def atom (i : ι) : Entry ι := [(1, i)]

def term (z : ℤ) (i : ι) : Entry ι := if z = 0 then [] else [(z, i)]

def scale (z : ℤ) (u : Entry ι) : Entry ι :=
  if z = 0 then [] else u.map fun t ↦ (z * t.1, t.2)

def rename (f : ι → κ) (u : Entry ι) : Entry κ :=
  u.map fun t ↦ (t.1, f t.2)

noncomputable def eval (b : ι → V) (u : Entry ι) : V :=
  (u.map fun t ↦ (t.1 : ℂ) • b t.2).sum

@[simp] theorem eval_nil (b : ι → V) : eval b [] = 0 := rfl

@[simp] theorem eval_atom (b : ι → V) (i : ι) : eval b (atom i) = b i := by
  simp [eval, atom]

@[simp] theorem eval_term (b : ι → V) (z : ℤ) (i : ι) :
    eval b (term z i) = (z : ℂ) • b i := by
  by_cases h : z = 0 <;> simp [eval, term, h]

@[simp] theorem eval_append (b : ι → V) (u v : Entry ι) :
    eval b (u ++ v) = eval b u + eval b v := by
  simp [eval]

@[simp] theorem eval_scale (b : ι → V) (z : ℤ) (u : Entry ι) :
    eval b (scale z u) = (z : ℂ) • eval b u := by
  by_cases h : z = 0
  · simp [h, scale]
  simp [scale, h, eval, List.smul_sum, smul_smul, Function.comp_def]

@[simp] theorem eval_rename (b : κ → V) (f : ι → κ) (u : Entry ι) :
    eval b (rename f u) = eval (b ∘ f) u := by
  simp [eval, rename, Function.comp_def]

theorem map_eval (g : V →ₗ[ℂ] W) (b : ι → V) (u : Entry ι) :
    g (eval b u) = eval (g ∘ b) u := by
  simp [eval, map_list_sum, Function.comp_def]

/-- Convert a formula on named vectors to a numbered table. -/
def number [FinEnum ι] (m : ι → ι → Entry ι) : IntegralTable :=
  ⟨FinEnum.card ι, fun i j ↦
    rename FinEnum.equiv (m (FinEnum.equiv.symm i) (FinEnum.equiv.symm j))⟩

variable {H : HF} {T : IntegralTable} {a b : Classes H}

/-- One ordered basis simultaneously realizes all the entries. -/
def Represents (T : IntegralTable) (a : Classes H) : Prop :=
  ∃ B : Basis (Fin T.rank) ℂ (Vec (radicalDim H)),
    ∀ i j, (rep a).val (B i) (B j) = eval B (T.mul i j)

theorem Represents.rank_eq (h : T.Represents a) : T.rank = radicalDim H := by
  obtain ⟨B, _⟩ := h
  simpa [Vec] using (Module.finrank_eq_card_basis B).symm

/-- The same table works in the radical of the actual algebra. -/
theorem Represents.basis (h : T.Represents a) :
    ∃ B : Basis (Fin T.rank) ℂ (powerSpace a.out.val 1),
      ∀ i j, (B i).val * (B j).val = eval (fun k ↦ (B k).val) (T.mul i j) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨f, hf, he, hm⟩ := rep_models a
  rw [← he]
  refine ⟨B.map (LinearEquiv.ofInjective f hf), ?_⟩
  intro i j
  change f (B i) * f (B j) = eval (f ∘ B) _
  rw [← hm, hB, map_eval]

theorem number_represents [FinEnum ι] (m : ι → ι → Entry ι)
    (β : Locus H) (B : Basis ι ℂ (Vec (radicalDim H)))
    (h : ∀ i j, β.val (B i) (B j) = eval B (m i j)) :
    (number m).Represents (ofLaw β) := by
  obtain ⟨g, hg⟩ := rep_ofLaw_orbit β
  let C := B.map g
  let e : ι ≃ Fin (FinEnum.card ι) := FinEnum.equiv
  refine ⟨C.reindex e, ?_⟩
  intro i j
  change _ = eval (C.reindex e) (rename e (m (e.symm i) (e.symm j)))
  have he : (C.reindex e) ∘ e = g.toLinearMap ∘ B := by
    ext k : 1
    simp [C]
  simp only [eval_rename, he, Basis.reindex_apply, C, Basis.map_apply, ← hg, h]
  exact map_eval g.toLinearMap B _

theorem Represents.unique (ha : T.Represents a) (hb : T.Represents b) : a = b := by
  obtain ⟨B, hB⟩ := ha
  obtain ⟨C, hC⟩ := hb
  let g := B.equiv C (Equiv.refl _)
  have hg : g.toLinearMap ∘ B = ⇑C := by
    ext k : 1
    simp [g]
  have he : transport g (rep a).val = (rep b).val := by
    refine C.ext fun i ↦ C.ext fun j ↦ ?_
    have hs (k) : g.symm (C k) = B k := g.symm_apply_eq.mpr (by simp [g])
    rw [transport_apply, hs, hs, hB, hC]
    exact (map_eval g.toLinearMap B _).trans (by rw [hg])
  have ho := (ofLaw_eq_iff (rep a) (rep b)).mpr (he ▸ transport_mem g (rep a).val)
  simpa only [ofLaw_rep] using ho

end IntegralTable
end FiniteHilbert
