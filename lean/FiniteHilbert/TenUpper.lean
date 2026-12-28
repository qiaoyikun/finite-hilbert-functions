import FiniteHilbert.TenNormal
import FiniteHilbert.TenShear
import FiniteHilbert.TenLabels
import FiniteHilbert.Classes

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

namespace Normal
open HilbertModality.Ternary HilbertModality.Ternary.Ten HilbertModality.Middle

variable {A : LocalModel} {n p : ℕ} {b c d l m : ℂ}
local notation "φ" => algebraMap ℂ A.carrier


/-- Six split presentations, six for each double order below the top,
six with y² = 0, and four with y² = x^k. -/
abbrev Index (n : ℕ) := Fin 6 ⊕ (Fin (n+1) × Fin 6) ⊕ Fin 4

def exponent {n : ℕ} (i : Fin (n+1)) := if i.val < n then i.val+3 else n+4
def plusIndex : Fin 4 → Fin 6 := ![0,2,4,5]

def doubleModel (n p : ℕ) (i : Fin 6) :=
  Table n p (dbl i).a (dbl i).b (dbl i).l (dbl i).m

def model {n : ℕ} : Index n → ∀ A : LocalModel, (Fin 3 → A.carrier) → Prop
  | .inl i => Fork n (fork i).a (fork i).b (fork i).l (fork i).m
  | .inr (.inl (p,i)) => doubleModel n (exponent p) i
  | .inr (.inr i) => doubleModel n (n+3) (plusIndex i)

def Covered (A : LocalModel) (n : ℕ) :=
  ∃ i : Index n, Nonempty (Model (model i) ≃ₐ[ℂ] A.carrier)

variable (hn : maximal A^(n+3+1) = ⊥) (hd : finrank ℂ A.carrier = n+4+(n+4))
include hn hd

theorem use_split {i} (h : S A n i) : Covered A n := by
  obtain ⟨x,y,z,g,h0,h1,h2,h3⟩ := h
  have hv : model (n := n) (.inl i) A ![x,y,z] :=
    ⟨vanish hn g.left,vanish hn g.mid,h0,h1,h2,h3⟩
  exact ⟨.inl i,realize hv (fork_bound _ _ _ _ _) hd
    (fun f hf ↦ g.onto hn f (hf 0) (hf 1) (hf 2))⟩

theorem use_double {i} (h : D A n p i) {j : Index n}
    (hj : model j = doubleModel n p i) : Covered A n := by
  obtain ⟨x,y,z,g,h0,h1,h2,h3⟩ := h
  have hv : doubleModel n p i A ![x,y,z] :=
    ⟨vanish hn g.left,top_zero hn (Ideal.pow_mem_pow g.left _) g.mid,h0,h1,h2,h3⟩
  refine ⟨j,?_⟩
  rw [hj]
  exact realize hv (sq_bound _ _ _ _ _ _) hd (fun f hf ↦ g.onto hn f (hf 0) (hf 1) (hf 2))

theorem use_zero {i} (h : D A n (n+4) i) : Covered A n := by
  refine use_double hn hd h (j := .inr (.inl (Fin.last n,i))) ?_
  simp [model,exponent]

theorem use_last {i} (h : D A n (n+3) i) : Covered A n := by
  fin_cases i
  · exact use_double hn hd h (j := .inr (.inr 0)) rfl
  · exact use_zero (i := 1) hn hd (merge (l := 1) hn h)
  · exact use_double hn hd h (j := .inr (.inr 1)) rfl
  · exact use_zero (i := 3) hn hd (merge (l := 0) hn h)
  · exact use_double hn hd h (j := .inr (.inr 2)) rfl
  exact use_double hn hd h (j := .inr (.inr 3)) rfl

theorem use_raw (hmod : (n+2)%3 ≠ 1) (h : Raw A n c d l m) : Covered A n := by
  obtain ⟨p,hp,hu,i,h⟩ := double_six hmod h
  by_cases he : p = n+4
  · subst p;exact use_zero hn hd h
  by_cases he' : p = n+3
  · subst p;exact use_last hn hd h
  let j : Fin (n+1) := ⟨p-3,by omega⟩
  refine use_double hn hd h (j := .inr (.inl (j,i))) ?_
  simp only [model,exponent,j,if_pos (by omega : p-3 < n),Nat.sub_add_cancel hp]

omit hn hd in
theorem upper (hmod : (n+2)%3 ≠ 1) (ha : HasHilbert A (FiniteHilbert.Ten.F n)) :
    Covered A n := by
  have hr : layerRank A 2 = 2 := by rw [ha.2.2.2];rfl
  have hn : maximal A^(n+3+1) = ⊥ := by
    rw [show n+3 = lastDegree (HilbertModality.Ternary.Ten.F n) by simp [HilbertModality.Ternary.Ten.F,block,lastDegree]]
    exact ha.2.2.1
  have ht : finrank ℂ (powerSpace A (n+3)) = 2 := by
    rw [ha.power_rank]
    change (List.drop (n+3) ([1,3] ++ List.replicate (n+2) 2)).sum = 2
    rw [show n+3 = ([1,3] : HF).length+(n+1) by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  have hd : finrank ℂ A.carrier = n+4+(n+4) := by
    rw [ha.finrank_sum]
    simp [FiniteHilbert.Ten.F,HilbertModality.Ternary.Ten.F,block,List.sum_replicate]
    omega
  obtain ⟨_,_,_,h⟩ := generators ha
  obtain ⟨x,y,z,h,dir,hx⟩ := direction h hn hr
  obtain ⟨y,h,hy⟩ := square_cases hn h hx dir
  have hm : y*z ∈ maximal A^(n+3) :=
    top_kernel hn (by omega) hr ht dir h.left
      (by rw [pow_two];exact Ideal.mul_mem_mul h.mid h.right) (by linear_combination y*hx)
  have hw : z^2 ∈ maximal A^(n+3) :=
    top_kernel hn (by omega) hr ht dir h.left (Ideal.pow_mem_pow h.right _)
      (by linear_combination z*hx)
  rcases hy with hy|hy
  · obtain ⟨b,c,l,m,hs⟩ := start_split hn h dir hx hy hm hw
    obtain ⟨i,hi⟩ := split_six hn hs
    exact use_split hn hd hi
  obtain ⟨d,c,hc⟩ := HilbertModality.Ternary.Ten.top_write hn h dir hx hm
  obtain ⟨m,l,hl⟩ := HilbertModality.Ternary.Ten.top_write hn h dir hx hw
  exact use_raw hn hd hmod (show Raw A n c d l m from ⟨x,y,z,⟨h,hn,hx,hy,hm,hw⟩,hc,hl⟩)


omit hn hd in
theorem injection (hmod : (n+2)%3 ≠ 1) :
    Nonempty (Classes (FiniteHilbert.Ten.F n) ↪ (FiniteHilbert.Ternary.layers n).V) := by
  let N := 6*(n+3)-2
  have hi : Nat.card (Index n) = N := by
    unfold Index N
    simp only [Nat.card_sum,Nat.card_prod,Nat.card_fin]
    omega
  let f := (Finite.equivFinOfCardEq hi).trans
    (Finite.equivFinOfCardEq (FiniteHilbert.Ternary.counts n).1).symm
  have hc (q : Classes (FiniteHilbert.Ten.F n)) : Covered q.out.val n :=
    upper hmod q.out.property
  unfold Covered at hc
  choose g hg using hc
  refine ⟨⟨fun x ↦ f (g x),fun x y hxy ↦ ?_⟩⟩
  have he := hg x
  rw [f.injective hxy] at he
  have hh : Isomorphic x.out.val y.out.val := ⟨he.some.symm.trans (hg y).some⟩
  simpa only [Quotient.out_eq] using
    Quotient.sound (s := algebraIsomorphism (FiniteHilbert.Ten.F n)) (a := x.out) (b := y.out) hh

end Normal

end FiniteHilbert.Ten
