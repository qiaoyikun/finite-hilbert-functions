import FiniteHilbert.HomogeneousColumns
import Mathlib.Algebra.Order.Group.PiLex

/-!
# An elimination order within each degree

The first block consists of the auxiliary variables. A zero auxiliary
degree means that a monomial uses only output variables. Ties are
broken by an arbitrary fixed lexicographic ordering of coordinates.
-/

noncomputable section
open Submodule
namespace FiniteHilbert.Uniform

variable {κ ι : Type} [Fintype κ] [Fintype ι]

def aux (a : κ ⊕ ι → ℕ) := ∑ i, a (.inl i)

def orderKey (a : κ ⊕ ι → ℕ) :
    ℕ ×ₗ Lex (Fin (Fintype.card (κ ⊕ ι)) → ℕ) :=
  toLex (aux a,toLex (a ∘ (Fintype.equivFin _).symm))

theorem key_injective : Function.Injective (orderKey (κ := κ) (ι := ι)) := by
  intro a b he
  have h := congrArg (fun z ↦ ofLex (ofLex z).2) he
  exact (Fintype.equivFin (κ ⊕ ι)).symm.surjective.injective_comp_right h

omit [Fintype ι] in
theorem aux_add (a b : κ ⊕ ι → ℕ) : aux (a+b) = aux a + aux b := by
  simp [aux,Finset.sum_add_distrib]

omit [Fintype ι] in
theorem aux_eq_zero {a : κ ⊕ ι → ℕ} : aux a = 0 ↔ ∀ i, a (.inl i) = 0 := by
  simp [aux,Finset.sum_eq_zero_iff]

theorem key_add {a b : κ ⊕ ι → ℕ} (h : orderKey a < orderKey b) (c : κ ⊕ ι → ℕ) :
    orderKey (a+c) < orderKey (b+c) := by
  rw [Prod.Lex.lt_iff] at h ⊢
  simp only [orderKey,ofLex_toLex,aux_add] at h ⊢
  rcases h with h|⟨he,h⟩
  · exact Or.inl (Nat.add_lt_add_right h _)
  refine Or.inr ⟨congrArg (· + aux c) he,?_⟩
  exact add_lt_add_right h (toLex (c ∘ (Fintype.equivFin _).symm))

def before (a : κ ⊕ ι → ℕ) := prior orderKey (block _ (weight a)) a

theorem finite_before (a : κ ⊕ ι → ℕ) : (before a).Finite :=
  (block_finite _ _).subset (Set.sep_subset _ _)

theorem before_aux {a b : κ ⊕ ι → ℕ} (h : b ∈ before a) : aux b ≤ aux a :=
  Prod.Lex.monotone_fst _ _ (le_of_lt h.2)

theorem before_add {a b : κ ⊕ ι → ℕ} (h : b ∈ before a) (c : κ ⊕ ι → ℕ) :
    b + c ∈ before (a + c) := by
  refine ⟨?_,key_add h.2 c⟩
  change weight _ = weight _
  rw [weight_add,weight_add,show weight b = weight a from h.1]

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {v : κ ⊕ ι → R} {a b : κ ⊕ ι → ℕ}

def Marked (v : κ ⊕ ι → R) (a : κ ⊕ ι → ℕ) :=
  col v a ∈ span ℂ (col v '' before a)

theorem Marked.add (h : Marked v a) (c : κ ⊕ ι → ℕ) : Marked v (a+c) := by
  let f := LinearMap.mulRight ℂ (col v c)
  have hf : f '' (col v '' before a) ⊆ col v '' before (a+c) := by
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b+c,before_add hb c,col_add v b c⟩
  have hm : f (col v a) ∈ map f (span ℂ (col v '' before a)) := ⟨_,h,rfl⟩
  rw [map_span] at hm
  unfold Marked
  rw [col_add]
  exact span_mono hf hm

theorem Marked.mono (h : Marked v a) (hle : a ≤ b) : Marked v b := by
  obtain ⟨c,rfl⟩ := exists_add_of_le hle
  exact h.add c


variable {G : Finset (κ ⊕ ι → ℕ)}

/-- A finite list generating precisely the marked monomials. -/
def Generates (v : κ ⊕ ι → R) (G : Finset (κ ⊕ ι → ℕ)) :=
  (∀ g ∈ G, Marked v g) ∧ ∀ a, Marked v a → ∃ g ∈ G, g ≤ a

theorem generators (v : κ ⊕ ι → R) : ∃ G, Generates v G := by
  obtain ⟨G,hG,hm⟩ := divisors {a | Marked v a}
  exact ⟨G,fun _ ha ↦ hG ha,hm⟩

theorem Generates.transfer {w : κ ⊕ ι → R} (h : Generates v G)
    (he : span ℂ (Set.range v) = span ℂ (Set.range w))
    (hp : ∀ g ∈ G, Marked w g) : Generates w G := by
  refine ⟨hp,fun a ha ↦ h.2 a ?_⟩
  have hh : span ℂ (col v '' block _ (weight a)) =
      span ℂ (col w '' block _ (weight a)) := by rw [col_span,col_span,he]
  refine (redundant_iff_of_span key_injective (block_finite _ _) hh ?_
    (show a ∈ block _ (weight a) from rfl)).mpr ha
  intro b hb
  rw [← show weight b = weight a from hb]
  intro h'
  obtain ⟨g,hg,hle⟩ := h.2 b h'
  exact (hp g hg).mono hle

/-- The columns in this block involve only the output variables. -/
def outputs (κ ι : Type) [Fintype κ] [Fintype ι] (n : ℕ) :=
  {a ∈ block (κ ⊕ ι) n | aux a = 0}

theorem outputs_finite (κ ι : Type) [Fintype κ] [Fintype ι] (n : ℕ) :
    (outputs κ ι n).Finite := (block_finite _ _).subset (Set.sep_subset _ _)

theorem before_outputs {n : ℕ} (h : a ∈ outputs κ ι n) :
    prior orderKey (outputs κ ι n) a = before a := by
  have he : weight a = n := h.1
  subst n
  exact Set.Subset.antisymm (fun _ hb ↦ ⟨hb.1.1,hb.2⟩)
    fun _ hb ↦ ⟨⟨hb.1,Nat.eq_zero_of_le_zero ((before_aux hb).trans h.2.le)⟩,hb.2⟩

theorem Generates.output {A : Type} [CommRing A] [Algebra ℂ A] {w : κ ⊕ ι → A}
    (h : Generates v G) (hp : ∀ g ∈ G, aux g = 0 → Marked w g)
    (ha : aux a = 0) (hm : Marked v a) : Marked w a := by
  obtain ⟨g,hg,hle⟩ := h.2 a hm
  have hz : aux g = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.sum_le_sum (fun i _ ↦ hle (.inl i))).trans ha.le)
  exact (hp g hg hz).mono hle

end FiniteHilbert.Uniform
