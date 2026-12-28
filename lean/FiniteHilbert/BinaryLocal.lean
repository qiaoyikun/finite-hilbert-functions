import FiniteHilbert.BinaryCompare
import FiniteHilbert.BinaryValencies

/-!
# Reading the incident edges of a vertex

Label zero denotes the pure power. A positive label k denotes B_k.
In incoming, none means a continuum of immediate sources.
-/

open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [Field K] [DecidableEq K]
  {H : HF} (D : Diagram H d) (ι : K →+* ℂ)

open scoped ENat

def lowerCodes (u : Fin d → K) : Finset ℕ :=
  if (points u).card ≤ 1 then ∅ else if (points u).card = 2 then {0} else labels u

def pairCode (u : Fin d → K) := ∑ k ∈ labels u, k

def incoming (u : Fin d → K) : Option ℕ :=
  if (points u).card ≤ 1 then some (d/2)
  else if (points u).card = 2 then
    if d-pairCode u = 1 then some 0 else if d-pairCode u = 2 then some 1 else none
  else some 0

def asENat : Option ℕ → ℕ∞
  | none => ⊤
  | some n => n

noncomputable def Diagram.code (k : ℕ) :=
  if k = 0 then D.one else D.twoPoint k

theorem Diagram.position (u : Fin d → K) :
    fiberDimension (D.vertex ι u) = min 3 (points u).card ∧
    (IsMax (D.vertex ι u) ↔ min 3 (points u).card = min 3 d) := by
  rw [vertex,D.dim,D.maximal,distinct_lift]
  exact ⟨rfl,Iff.rfl⟩

include ι in
theorem pairCode_spec {u : Fin d → K} (h : (points u).card = 2) :
    Valid d (pairCode u) ∧ labels u = {pairCode u} := by
  have ht : distinct (ι ∘ u) = 2 := (distinct_lift ι _).trans h
  have hd := distinct_le (ι ∘ u)
  let i : Fin d := ⟨0,by omega⟩
  have hs : labels u = {minor (ι ∘ u) i} := (sizes_lift ι u).symm.trans (pair_sizes ht i)
  have he : pairCode u = minor (ι ∘ u) i := by simp [pairCode,hs]
  rw [he]
  exact ⟨Diagram.lower_labels (u := ι ∘ u) ht.ge (mem_sizes.mpr ⟨i,rfl⟩),hs⟩

theorem Diagram.pair_vertex {u : Fin d → K} (h : (points u).card = 2) :
    D.vertex ι u = D.twoPoint (pairCode u) := by
  obtain ⟨hk,hs⟩ := pairCode_spec ι h
  rw [vertex,D.two_iff hk,distinct_lift,sizes_lift,hs]
  simp [h]

theorem Diagram.local_counts (hd : 0 < d) (u : Fin d → K) :
    Moduli.valencies (D.vertex ι u) =
      (asENat (incoming u),↑(lowerCodes u).card) := by
  have hn := distinct_pos hd (ι ∘ u)
  rw [distinct_lift] at hn
  by_cases h₁ : (points u).card ≤ 1
  · have he := (D.one_iff hd (ι ∘ u)).mpr (by rw [distinct_lift]; omega)
    simp [vertex,he,D.valencies_one hd,incoming,lowerCodes,h₁,asENat]
  by_cases h₂ : (points u).card = 2
  · rw [D.pair_vertex ι h₂,D.valencies_two (pairCode_spec ι h₂).1]
    simp only [incoming,lowerCodes,if_neg h₁,if_pos h₂,Finset.card_singleton,Nat.cast_one]
    split_ifs <;> simp [asENat]
  have ht : 3 ≤ distinct (ι ∘ u) := by rw [distinct_lift]; omega
  simp [vertex,D.valencies_many ht,sizes_lift,incoming,lowerCodes,h₁,h₂,asENat]

theorem Diagram.incoming_none (hd : 0 < d) (u : Fin d → K) :
    incoming u = none ↔ Nonempty (Moduli.Sources (D.vertex ι u) ≃ ℂ) := by
  have he := congrArg Prod.fst (D.local_counts ι hd u)
  change {x | Arrow x (D.vertex ι u)}.encard = asENat (incoming u) at he
  have ht : incoming u = none ↔ Infinite (Moduli.Sources (D.vertex ι u)) := by
    rw [← show {x | Arrow x (D.vertex ι u)}.Infinite ↔
      Infinite (Moduli.Sources (D.vertex ι u)) from Set.infinite_coe_iff.symm,
        ← Set.encard_eq_top_iff,he]
    cases incoming u <;> simp [asENat]
  rw [ht]
  exact ⟨fun h ↦ Moduli.sources_continuum _,fun ⟨e⟩ ↦ Infinite.of_injective _ e.symm.injective⟩

theorem Diagram.local_targets (hd : 0 < d) (u : Fin d → K) :
    Flags.children (D.vertex ι u) = D.code '' ↑(lowerCodes u) ∧
      Set.InjOn D.code ↑(lowerCodes u) := by
  have hn := distinct_pos hd (ι ∘ u)
  rw [distinct_lift] at hn
  by_cases h₁ : (points u).card ≤ 1
  · have he := (D.one_iff hd (ι ∘ u)).mpr (by rw [distinct_lift]; omega)
    have hc : Flags.children D.one = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun a ha ↦ ha.1.not_ge (D.bot hd a)
    simp [vertex,he,hc,lowerCodes,h₁]
  by_cases h₂ : (points u).card = 2
  · have hc : Flags.children (D.vertex ι u) = {D.one} := by
      ext a
      obtain ⟨v,rfl⟩ := D.onto a
      change Arrow (D.map (ι ∘ u)) (D.map v) ↔ _
      simp [D.arrow,distinct_lift,h₂,D.one_iff hd]
    simp [hc,lowerCodes,h₁,h₂,code]
  have ht : 3 ≤ distinct (ι ∘ u) := by rw [distinct_lift]; omega
  rw [vertex,D.children_many ht,lowerCodes,if_neg h₁,if_neg h₂,← sizes_lift ι]
  have hb := lower_labels (u := ι ∘ u) (by omega)
  have he : Set.EqOn D.twoPoint D.code ↑(sizes (ι ∘ u)) :=
    fun _ hk ↦ (if_neg (Nat.ne_of_gt (hb hk).1)).symm
  exact ⟨Set.image_congr he,(D.two_inj.mono hb).congr he⟩

end FiniteHilbert.BinaryForms
