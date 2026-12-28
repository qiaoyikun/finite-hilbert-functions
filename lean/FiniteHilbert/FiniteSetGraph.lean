import FiniteHilbert.PolyPack
import FiniteHilbert.EnumerateFibre

/-!
# The graph of a polynomial encoding of a finite constructible fibre
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Codes

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]
  {R : Fibers.Relation ι κ}

def listed (R : Fibers.Relation ι κ) (p q : J → ℕ) (n : ℕ) (x : ι → ℂ) : Set (J → ℂ) :=
  {y | ∃ v : Fin n → κ → ℂ, (Function.Injective v ∧ Set.range v = R x) ∧
    ∀ j, y j = ((block Finset.univ v).coeff (p j)).coeff (q j)}

theorem listed_def (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (p q : J → ℕ) (n : ℕ) :
    ConstructibleSet (Fibers.graph (listed R p q n)) := by
  let A := (ι ⊕ J) ⊕ Fin n × κ
  let x (z : A → ℂ) (i : ι) := z (.inl (.inl i))
  let v (z : A → ℂ) (i : Fin n) (j : κ) := z (.inr (i,j))
  have hv (i j) : PolyOn id (fun z ↦ v z i j) := PolyOn.coord id _
  have hl := Uniform.listing h hf x v (fun _ ↦ PolyOn.coord id _) hv
  have he (j : J) := constructible_eq
    (PolyOn.coord id (Sum.inl (Sum.inr j))) (poly_block hv Finset.univ (p j) (q j))
  convert (hl.inter (constructible_iInter he)).project using 1
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨fun r ↦ w r.1 r.2,hw,he⟩
  rintro ⟨w,hw,he⟩
  exact ⟨fun i j ↦ w (i,j),hw,he⟩

def packed (R : Fibers.Relation ι κ) (hf : ∀ x, (R x).Finite) (p q : J → ℕ)
    (x : ι → ℂ) (j : J) : ℂ :=
  ((pack (hf x).toFinset).coeff (p j)).coeff (q j)

theorem packed_graph (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (p q : J → ℕ) :
    ConstructibleSet (Fibers.graph (fun x ↦ {packed R hf p q x})) := by
  obtain ⟨B,hB⟩ := Uniform.finite_bound h hf
  convert constructible_iUnion (fun n : Fin (B+1) ↦ listed_def h hf p q n.val) using 1
  ext z
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  rw [Set.mem_iUnion]
  change y = packed R hf p q x ↔ ∃ n : Fin (B+1), y ∈ listed R p q n.val x
  constructor
  · intro he
    obtain ⟨v,hi,hr⟩ := Uniform.exists_listing (hf x)
    refine ⟨⟨_,Nat.lt_succ_of_le (hB x)⟩,v,⟨hi,hr⟩,fun j ↦ ?_⟩
    rw [he,packed,pack_listing (hf x) hi hr]
  rintro ⟨n,v,⟨hi,hr⟩,he⟩
  funext j
  rw [packed,pack_listing (hf x) hi hr,he]

end FiniteHilbert.Codes
