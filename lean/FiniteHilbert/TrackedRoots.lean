import FiniteHilbert.RootPositions

/-! The tuple and the block list must follow the same projectivity. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}

def relabel {K K' : Type*} (L : Blocks K) (f : K → K') : Blocks K' :=
  L.map fun z ↦ (f z.1,z.2)

theorem relabel_size {K K' : Type*} (P : Blocks K) (f : K → K') :
    size (relabel P f) = size P := by simp [relabel,size,Function.comp_def]

theorem relabel_valid {K K' : Type*} {P : Blocks K} (h : valid P) (f : K → K') :
    valid (relabel P f) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact h _ hu

theorem Positions.move (hi : Positions L u ι) (a b c d : ℂ) :
    relabel L ((fun i ↦ Segre.move a b c d (u i)) ∘ ι) = moved L a b c d := by
  apply List.map_congr_left
  intro z hz
  simp [hi z hz]

theorem avoids_tuple (hu : Roots L u) {a b : ℂ} (hp : Avoids L a b)
    (i : Fin n) : a+b*u i ≠ 0 := by
  have hn := product_ne hp
  exact Finset.prod_ne_zero_iff.mp
    ((hu a b) ▸ hn : ∏ i, (a+b*u i) ≠ 0) i (Finset.mem_univ _)

theorem move_image (hu : Roots L u) {a b c d : ℂ} (hd : a*d-b*c ≠ 0)
    (hp : Avoids L a b) : Segre.move a b c d ∘ u ∈ BinaryForms.images u := by
  refine (BinaryForms.descent (RingHom.id ℂ) u (Segre.move a b c d ∘ u)).mpr
    ⟨d,c,b,a,sub_ne_zero.mp (by rwa [mul_comm c]),fun i ↦ ?_⟩
  change c+u i*d = Segre.move a b c d (u i)*(a+u i*b)
  rw [Segre.move,mul_comm (u i) d,mul_comm (u i) b,div_mul_cancel₀ _ (avoids_tuple hu hp i)]

theorem track (hu : Roots L u) (hi : Positions L u ι) (h : Match L M) :
    ∃ v ∈ BinaryForms.images u, Roots M v ∧ (relabel L (v ∘ ι)).Perm M := by
  obtain ⟨a,b,c,d,hd,hp,he⟩ := h
  have hn := product_ne hp
  let v : Vec n := Segre.move a b c d ∘ u
  refine ⟨v,move_image hu hd hp,?_,?_⟩
  · intro r s
    apply mul_left_cancel₀ hn
    have heq : product M r s = product (moved L a b c d) r s := (he.symm.map _).prod_eq
    rw [heq,← product_move hp,hu,hu,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ root_factor (avoids_tuple hu hp i) c d r s
  rw [show relabel L (v ∘ ι) = _ from hi.move a b c d]
  exact he

end FiniteHilbert.Segre.Collision
