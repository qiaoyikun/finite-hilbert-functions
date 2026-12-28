import FiniteHilbert.CommonPairs

/-! Recover the degree from the unlabelled order. In degree
two the upper cover of the bottom has no sources. In every
other even degree there is a pair with just one common source.
Neither occurs in odd degree. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}
open Presentation Parameters Descent
variable {H : HF} (D : Diagram H d) {x y : Classes H}
variable {k : Subfield ℂ} {S : Set (Classes H)}
variable {i j : ℕ} {G : HF} {e : ℕ} {T : Set (Classes G)} {L : Subfield ℂ}
variable {D} {E : Diagram G e} (h : FieldVertices D k S) (g : FieldVertices E L T)

def parityTest {α : Type*} [PartialOrder α] (o : α) : Prop :=
  ∃ a b, Arrow a o ∧ Arrow b o ∧
    (a = b ∧ (joint a b).encard = 0 ∨ a ≠ b ∧ (joint a b).encard = 1)

theorem parity (hd : 2 ≤ d) : parityTest (bottom (by omega : 0 < d) h) ↔ Even d := by
  have hp : 0 < d := by omega
  constructor
  · rintro ⟨a,b,ha,hb,hh⟩
    obtain ⟨i,hi,rfl⟩ := exists_atom h hp ha
    obtain ⟨j,hj,rfl⟩ := exists_atom h hp hb
    by_cases he : i = j
    · subst j
      have hz := (hh.resolve_right (fun e ↦ e.1 rfl)).2
      rw [same_size] at hz
      have h₁ : d-i = 1 := by
        by_contra hf
        rw [if_neg hf] at hz
        split at hz <;> simp at hz
      unfold Valid at hi
      exact ⟨1,by omega⟩
    have h₁ := (hh.resolve_left (fun e ↦ atom_ne h hi hj he e.1)).2
    rw [joint_size h hi hj he] at h₁
    have h₂ : i+j+1 = d := by
      by_contra hf
      simp [hf] at h₁
    unfold Valid at hi hj
    exact ⟨d/2,by omega⟩
  rintro ⟨m,hm⟩
  have hi : Valid d m := by unfold Valid; omega
  by_cases h₂ : m = 1
  · exact ⟨_,_,atom_arrow h hp hi,atom_arrow h hp hi,
      .inl ⟨rfl,by rw [same_size,if_pos (by omega)]⟩⟩
  have hj : Valid d (m-1) := by unfold Valid; omega
  have hne : m ≠ m-1 := by omega
  exact ⟨_,_,atom_arrow h hp hi,atom_arrow h hp hj,
    .inr ⟨atom_ne h hi hj hne,by rw [joint_size h hi hj hne,if_pos (by omega)]⟩⟩

theorem joint_congr {α β : Type*} [PartialOrder α] [PartialOrder β]
    (q : α ≃o β) (a b : α) :
    (joint a b).encard = (joint (q a) (q b)).encard :=
  Set.encard_congr (q.toEquiv.subtypeEquiv fun _ ↦
    and_congr (apply_covBy_apply_iff q).symm (apply_covBy_apply_iff q).symm)

theorem parity_map {α β : Type*} [PartialOrder α] [PartialOrder β]
    (q : α ≃o β) {o : α} (ht : parityTest o) : parityTest (q o) := by
  obtain ⟨a,b,ha,hb,hh⟩ := ht
  refine ⟨q a,q b,(apply_covBy_apply_iff q).mpr ha,(apply_covBy_apply_iff q).mpr hb,?_⟩
  rwa [q.injective.eq_iff,← joint_congr,ne_eq,q.injective.eq_iff]

theorem bottom_eq (hd : 0 < d) (he : 0 < e) (q : S ≃o T) :
    q (bottom hd h) = bottom he g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x,hx⟩ := q.surjective (bottom he g)
    rw [← hx,q.le_iff_le]
    exact D.bot hd _
  exact E.bot he _

include h g in
theorem degree_eq (hd : 2 ≤ d) (he : 2 ≤ e) (q : S ≃o T) : d = e := by
  have hd' : 0 < d := by omega
  have he' : 0 < e := by omega
  have ho := bottom_eq h g hd' he' q
  have hp : Even d ↔ Even e := by
    rw [← parity h hd,← parity g he,← ho]
    exact ⟨parity_map q,fun hq ↦ by simpa using parity_map q.symm hq⟩
  have hn : {x : S | Arrow x (bottom hd' h)}.encard =
      {y : T | Arrow y (bottom he' g)}.encard := by
    rw [← ho]
    exact Set.encard_congr (q.toEquiv.subtypeEquiv fun a ↦ (apply_covBy_apply_iff q).symm)
  rw [bottom_size,bottom_size] at hn
  have heq : d/2 = e/2 := Nat.cast_injective hn
  rw [Nat.even_iff,Nat.even_iff] at hp
  omega

end FiniteHilbert.BinaryForms.Common
