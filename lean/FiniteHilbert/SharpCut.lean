import FiniteHilbert.DimensionBound

/-!
# Equality in the lower bound for orbit dimension

A proper cut of the variables contributes its entire rectangle of
substitutions. At equality the rectangle has a single row or column,
and shiftedness determines its position.
-/

open HilbertModality
namespace FiniteHilbert.Monomial.Sharp

inductive Side where
  | first
  | last
  deriving DecidableEq, Repr

variable {n : ℕ} (hn : 2 ≤ n)

def lo : Fin n := ⟨0,by omega⟩
def hi : Fin n := ⟨n-1,by omega⟩

def Side.allowed (s : Side) (hn : 2 ≤ n) : Finset (Fin n) :=
  match s with
  | .first => {lo hn}ᶜ
  | .last => {hi hn}

def rectangle (A : Finset (Fin n)) : Finset (Fin n × Word n) :=
  (Aᶜ ×ˢ A).image (fun p ↦ (p.1,{p.2}))

theorem rectangle_card (A : Finset (Fin n)) :
    (rectangle A).card = Aᶜ.card * A.card := by
  rw [rectangle,Finset.card_image_of_injective,Finset.card_product]
  exact fun _ _ he ↦ Prod.ext (Prod.mk.inj he).1
    (Multiset.singleton_inj.mp (Prod.mk.inj he).2)

theorem rectangle_single (A : Finset (Fin n)) (i j : Fin n) :
    (i,({j} : Word n)) ∈ rectangle A ↔ i ∉ A ∧ j ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,e⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,he⟩ := Prod.mk.inj e
    obtain rfl := Multiset.singleton_inj.mp he
    exact (Finset.mem_product.mp hab).imp_left Finset.mem_compl.mp
  exact fun h ↦ Finset.mem_image.mpr
    ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_compl.mpr h.1,h.2⟩,rfl⟩

theorem Side.rectangle_card (s : Side) (hn : 2 ≤ n) :
    (rectangle (s.allowed hn)).card = n-1 := by
  rw [Sharp.rectangle_card]
  cases s <;> simp [allowed,Finset.card_compl]

theorem partial_cut {A : Finset (Fin n)} (ha : 0 < A.card) (hc : 0 < Aᶜ.card)
    (he : (rectangle A).card ≤ n-1) :
    (rectangle A).card = n-1 ∧ (Aᶜ.card = 1 ∨ A.card = 1) := by
  have hsum : Aᶜ.card + A.card = n := by
    rw [Finset.card_compl,Fintype.card_fin]
    have h := Finset.card_le_univ A
    rw [Fintype.card_fin] at h
    omega
  have hm : (rectangle A).card = n-1 + (Aᶜ.card-1)*(A.card-1) := by
    rw [rectangle_card]
    have ha' : A.card = (A.card-1)+1 := by omega
    have hc' : Aᶜ.card = (Aᶜ.card-1)+1 := by omega
    nth_rw 1 [ha',hc']
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have hp : (Aᶜ.card-1)*(A.card-1) = 0 := by omega
  exact ⟨by omega,(Nat.mul_eq_zero.mp hp).imp (fun _ ↦ by omega) (fun _ ↦ by omega)⟩

variable {D : Finset (Word n)}

theorem obstruction_of (h : ∀ u v, u+v ∈ D → v ∈ D)
    {i : Fin n} {u t : Word n} (hu : u ≠ 0) (hi : {i}+t ∉ D) (ht : u+t ∈ D) :
    (i,u) ∈ obstructions D := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_erase.mpr ⟨hu,h t u ?_⟩⟩,t,h _ _ ht,hi,ht⟩
  exact add_comm u t ▸ ht

theorem rectangle_subset (h : ∀ u v, u+v ∈ D → v ∈ D) (t : Word n) :
    rectangle (extensions D t) ⊆ obstructions D := by
  intro p hp
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  exact obstruction_of h (Multiset.singleton_ne_zero j)
    (mt mem_extensions.mpr (Finset.mem_compl.mp hi)) (mem_extensions.mp hj)

theorem allowed_of_extreme (h : Shifted D) (t : Word n)
    (he : (extensions D t)ᶜ.card = 1 ∨ (extensions D t).card = 1) :
    ∃ s : Side, extensions D t = s.allowed hn := by
  rcases he with he|he
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp he
    have heq : i = lo hn := by
      by_contra hne
      have hlt : lo hn < i := lt_of_le_of_ne (Nat.zero_le i.val) (Ne.symm hne)
      have hlo : lo hn ∈ extensions D t := by
        by_contra h0
        have hm := Finset.mem_compl.mpr h0
        rw [hi,Finset.mem_singleton] at hm
        exact hne hm.symm
      exact Finset.mem_compl.mp (hi.symm ▸ Finset.mem_singleton_self i)
        (mem_extensions.mpr (h hlt _ (mem_extensions.mp hlo)))
    refine ⟨.first,?_⟩
    rw [Side.allowed,← heq,← hi,compl_compl]
  obtain ⟨i,hi'⟩ := Finset.card_eq_one.mp he
  have heq : i = hi hn := by
    by_contra hne
    have hlt : i < hi hn := lt_of_le_of_ne (show i.val ≤ n-1 by omega) hne
    have hm : hi hn ∈ extensions D t := mem_extensions.mpr
      (h hlt _ (mem_extensions.mp (hi'.symm ▸ Finset.mem_singleton_self i)))
    rw [hi',Finset.mem_singleton] at hm
    exact hne hm.symm
  exact ⟨.last,by rw [hi',heq]; rfl⟩

variable {H : HF} {S : Finset (Word (embDim H))}

theorem sharp_rectangle (h : Diagram H S) (hs : Shifted S) (hw : wellFormed H = true)
    (hf : ¬(H = [1] ∨ f1 H = true)) (hn : 2 ≤ embDim H) :
    (obstructions S).card = embDim H-1 ↔
      ∃ s : Side, obstructions S = rectangle (s.allowed hn) := by
  constructor
  · intro he
    have hm := mt (h.full_of_all_moves hw) hf
    push_neg at hm
    obtain ⟨i,j,t,hi,hj⟩ := hm
    have hsub := rectangle_subset h.down t
    have ha := Finset.card_pos.mpr (show (extensions S t).Nonempty from ⟨i,mem_extensions.mpr hi⟩)
    have hc := Finset.card_pos.mpr (show (extensions S t)ᶜ.Nonempty from
      ⟨j,Finset.mem_compl.mpr (mt mem_extensions.mp hj)⟩)
    obtain ⟨hd,hc'⟩ := partial_cut ha hc ((Finset.card_le_card hsub).trans_eq he)
    obtain ⟨s,hs'⟩ := allowed_of_extreme hn hs t hc'
    exact ⟨s,by rw [← hs']; exact (Finset.eq_of_subset_of_card_le hsub (he.trans hd.symm).le).symm⟩
  rintro ⟨s,he⟩
  rw [he,s.rectangle_card]

end FiniteHilbert.Monomial.Sharp
