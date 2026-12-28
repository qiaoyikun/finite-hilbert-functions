import FiniteHilbert.EightTable
import FiniteHilbert.EightShear
import FiniteHilbert.EightDouble
import FiniteHilbert.Classes

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

open Binary Binary.Eight Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

abbrev Code (s : ℕ) := Fin (2*s+1) ⊕ Fin (s+2)

def Pure (n : ℕ) (A : LocalModel) :=
  Cubic A (if n = 2 then 1 else 0) (if n = 1 then 1 else 0)
    (if n = 4 then 1 else 0) (if n = 3 then 1 else 0)

def model {s : ℕ} : Code s → ∀ A : LocalModel, (Fin 2 → A.carrier) → Prop
  | .inl i => Table (s+3) (if i.val = 2 then 1 else 0) (if i.val = 1 then 1 else 0)
    (if i.val = 4 then 1 else 0) (if i.val = 3 then 1 else 0)
  | .inr i => Simple (s+3) (i.val+2)

variable {s : ℕ}

theorem pure_range (hn : maximal A^6 = ⊥) (hs : maximal A^(s+3+1) = ⊥)
    (h : Cubic A a b c d) : ∃ i : Fin (2*s+1), Pure i.val A := by
  by_cases h0 : s = 0
  · subst s
    obtain ⟨x,y,g,he⟩ := h
    have hy := cube_mem g he
    rw [show maximal A^4 = ⊥ from hs,Ideal.mem_bot] at hy
    exact ⟨0,x,y,g,by simp [hy]⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩ := h.normal hn
  rcases hb with rfl|rfl
  swap
  · exact ⟨⟨1,by omega⟩,reduce_quartic hn h⟩
  rcases ha with rfl|rfl
  swap
  · exact ⟨⟨2,by omega⟩,reduce_linear hn h⟩
  by_cases h1 : s = 1
  · subst s
    obtain ⟨x,y,g,he⟩ := h
    obtain ⟨hx,hy⟩ := g.vanish (e := 4) hs
    exact ⟨0,x,y,g,by simpa [mul_assoc (φ c),hy,hx] using he⟩
  rcases hd with rfl|rfl
  · rcases hc with rfl|rfl
    · exact ⟨0,h⟩
    exact ⟨⟨4,by omega⟩,h⟩
  exact ⟨⟨3,by omega⟩,reduce_quintic hn h⟩

theorem upper (hs : s ≤ 2) (ha : HasHilbert A (F s)) :
    ∃ i : Code s, Nonempty (Model (model i) ≃ₐ[ℂ] A.carrier) := by
  let e := s+3
  have hr : layerRank A 3 = 3 := by rw [ha.2.2.2];rfl
  have hn : maximal A^(e+1) = ⊥ := by rw [← degree];exact ha.2.2.1
  have hl : 3 ≤ e := by unfold e;omega
  have h6 : maximal A^6 = ⊥ :=
    bot_unique ((Ideal.pow_le_pow_right (by unfold e;omega : e+1 ≤ 6)).trans hn.le)
  have hd : finrank ℂ A.carrier = e+1+(e+(e-1)) := by
    rw [ha.finrank_sum]
    simp [F,Binary.Eight.F,e,block,List.sum_replicate]
    omega
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,h,hy⟩ := pivot h hr
  rcases hy with hy|⟨r,hr⟩
  · obtain ⟨a,b,c,d,hc⟩ := triple h6 h hy
    obtain ⟨i,x,y,g,he⟩ := pure_range (s := s) h6 hn hc
    obtain ⟨hx,hy⟩ := g.vanish hn
    have hz : x^(e-1)*y^2 ∈ maximal A^(e+1) := by
      rw [show maximal A^(e+1) = maximal A^(e-1)*maximal A^2 by
        rw [← pow_add,show e-1+2 = e+1 by omega]]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow g.left _) (Ideal.pow_mem_pow g.right _)
    rw [hn] at hz
    have hp : model (s := s) (.inl i) A ![x,y] := ⟨hx,hy,hz,he⟩
    exact ⟨.inl i,realize hp (triple_bound _ _ _ _ _) hd
      (fun f hf ↦ g.onto hn f (hf 0) (hf 1))⟩
  obtain ⟨x,y,p,hg,hp⟩ := simple h hn hr
  obtain ⟨y,k,hg,hk,he⟩ := double_range hn hl hg hp
  obtain ⟨hx,hy⟩ := hg.vanish hn
  let i : Fin (s+2) := ⟨k,by unfold e at hk;omega⟩
  have hi : model (s := s) (.inr i) A ![x,y] := ⟨hx,hy,(hg.swap.vanish hn).1,he⟩
  exact ⟨.inr i,realize hi (simple_bound _ _) hd
    (fun f hf ↦ hg.onto hn f (hf 0) (hf 1))⟩

theorem injection (hs : s ≤ 2) : Nonempty (Classes (F s) ↪ Fin (3*s+3)) := by
  have h : Nat.card (Code s) = 3*s+3 := by
    rw [Nat.card_sum,Nat.card_fin,Nat.card_fin]
    omega
  let f := Finite.equivFinOfCardEq h
  choose g hg using fun q : Classes (F s) ↦ upper hs q.out.property
  refine ⟨⟨fun x ↦ f (g x),fun x y hxy ↦ ?_⟩⟩
  have he := hg x
  rw [f.injective hxy] at he
  have hh : Isomorphic x.out.val y.out.val := ⟨he.some.symm.trans (hg y).some⟩
  simpa only [Quotient.out_eq] using
    Quotient.sound (s := algebraIsomorphism (F s)) (a := x.out) (b := y.out) hh

end FiniteHilbert.Eight
