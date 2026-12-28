import FiniteHilbert.ScalarVariation
import FiniteHilbert.TernaryArcs

/-!
# The nine differentiated cubic relations of F12

We keep the two equations for x²y and x²z separate. The other seven
relate a mixed cubic to a multiple of the last pure power.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Twelve
open Spine Variation

abbrev dim (s : ℕ) := radicalDim (HilbertModality.Ternary.F s)
abbrev Input (s : ℕ) := Images 3 (dim s)

variable {s p q r : ℕ} (B : FrameAt s) (C : Pair)

def words : Chart (law B C) (three (W B C)) B :=
  tripleChart B _ _ xp yp zp (comm B C) (assoc B C (by omega))
    (mul B C (by omega)) pos (W_basis B C)

theorem end_power : powerFromOne (law B C) (s+4) = ⊥ := by
  simpa only [HilbertModality.Ternary.degree] using (mem B C).2.2.2.1

theorem tail_dim : finrank ℂ (powerFromOne (law B C) 2) = s+2 := by
  rw [(mem B C).2.2.2.2 2 (by rw [HilbertModality.Ternary.degree]; omega)]
  simp [HilbertModality.Ternary.F,block,List.sum_replicate]
  omega

theorem pure_agree (u : Input s) (hp : 0 < p) (hp' : p ≤ s+4) :
    (words B C).Agree u ![p,0,0] := by
  have h := (words B C).agree_label u (.inl ⟨p-1,by omega⟩)
  change (words B C).Agree u ![p-1+1,0,0] at h
  rwa [Nat.sub_add_cancel hp] at h

theorem mixed_agree (u : Input s) (hq : 0 < q+r) (hl : p+q+r < 3) :
    (words B C).Agree u ![p,q,r] := by
  have h := (words B C).agree_label u (.inr (tag p q r))
  obtain ⟨h₁,h₂,h₃⟩ := tag_ok (e := s+4) hq hl
  let a : Key (s+4) := .inr (tag p q r)
  change (words B C).Agree u ![xp a,yp a,zp a] at h
  unfold a at h
  rwa [h₁,h₂,h₃] at h

def rate (p q r : ℕ) := vary (law B C) (three (W B C)) ![p,q,r]

def error (q r : ℕ) := rate B C (3-(q+r)) q r - C.entry q r • rate B C (s+4) 0 0

def first := (error B C 1 0).prod (error B C 0 1)

def transverse : Fin 7 → ℕ × ℕ := ![(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]

theorem transverse_bounds : ∀ i, 2 ≤ (transverse i).1+(transverse i).2 ∧
    (transverse i).1+(transverse i).2 ≤ 3 := by decide

def rest : Input s →ₗ[ℂ] (Fin 7 → Vec (dim s)) :=
  LinearMap.pi fun i ↦ error B C (transverse i).1 (transverse i).2

def relations := (first B C).prod (rest B C)

theorem edge_agree (u : Input s) (hq : 0 < q+r) (hl : p+q+r = 3) :
    (words B C).Agree u ![p,q,r] ↔ error B C q r u = 0 := by
  have ht := pure_agree B C u (show 0 < s+4 by omega) le_rfl
  rw [Chart.Agree,three_triple,W_pure] at ht
  rw [Chart.Agree,three_triple,W_edge B C hq hl,map_smul,ht,error,sub_apply,smul_apply,
    sub_eq_zero,show 3-(q+r) = p by omega]
  exact eq_comm

theorem all_errors (u : Input s) (hu : relations B C u = 0) (hq : 0 < q+r) (hl : q+r ≤ 3) :
    error B C q r u = 0 := by
  have h₁ : error B C 1 0 u = 0 := congrArg (fun v ↦ v.1.1) hu
  have h₂ : error B C 0 1 u = 0 := congrArg (fun v ↦ v.1.2) hu
  have h₃ (i : Fin 7) : error B C (transverse i).1 (transverse i).2 u = 0 :=
    congrArg (fun v ↦ v.2 i) hu
  have t : ∀ a b : Fin 4, 0 < a.val+b.val → a.val+b.val ≤ 3 →
      (a.val,b.val) = (1,0) ∨ (a.val,b.val) = (0,1) ∨ ∃ i, (a.val,b.val) = transverse i := by
    decide
  rcases t ⟨q,by omega⟩ ⟨r,by omega⟩ hq hl with h|h|⟨i,h⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact h₁
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact h₂
  rw [show q = _ from congrArg Prod.fst h,show r = _ from congrArg Prod.snd h]
  exact h₃ i

theorem agree_above (u : Input s) (hu : relations B C u = 0)
    (hq : 0 < q+r) (hl : 3 < p+q+r) : (words B C).Agree u ![p,q,r] := by
  let j := min q 3
  let k := min r (3-j)
  let i := 3-(j+k)
  have hj : j ≤ q := min_le_left _ _
  have hk : k ≤ r := min_le_left _ _
  have hi : i ≤ p := by dsimp [i,k,j]; omega
  have ht : 0 < j+k := by dsimp [k,j]; omega
  have hm : i+j+k = 3 := by dsimp [i,k,j]; omega
  have ha : (words B C).Agree u ![i,j,k] :=
    (edge_agree B C u ht hm).mpr (all_errors B C u hu ht (by omega))
  have he : ![p,q,r] = ![i,j,k] + ![p-i,q-j,r-k] := by
    rw [add_three,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,Nat.add_sub_of_le hk]
  rw [he]
  refine (words B C).agree_multiple (end_power B C) (by omega)
    (triple_ne (by omega)) (triple_ne (by omega)) ha
    (pure_agree B C u (show 0 < s+4 by omega) le_rfl)
    (degree_three _ _ _) (c := C.entry j k) ?_
  rw [three_triple,three_triple,W_edge B C ht hm,W_pure]

theorem relations_iff (u : Input s) :
    relations B C u = 0 ↔ ∀ v, v ≠ 0 → (words B C).Agree u v := by
  rw [triple_forall]
  constructor
  · intro hu p q r hp
    by_cases hh : s+4 < p+q+r
    · exact (words B C).agree_high (end_power B C) u (by rwa [degree_three])
    by_cases hn : 0 < q+r
    · rcases lt_trichotomy (p+q+r) 3 with hl|hl|hl
      · exact mixed_agree B C u hn hl
      · exact (edge_agree B C u hn hl).mpr (all_errors B C u hu hn (by omega))
      exact agree_above B C u hu hn hl
    rw [show q = 0 by omega,show r = 0 by omega]
    exact pure_agree B C u (by omega) (by omega)
  intro h
  have hz (a b : ℕ) (h₁ : 0 < a+b) (h₂ : a+b ≤ 3) : error B C a b u = 0 :=
    (edge_agree B C u h₁ (show 3-(a+b)+a+b = 3 by omega)).mp (h _ _ _ (by omega))
  refine Prod.ext (Prod.ext (hz 1 0 (by decide) (by decide)) (hz 0 1 (by decide) (by decide)))
    (funext fun i ↦ ?_)
  have hi := transverse_bounds i
  exact hz (transverse i).1 (transverse i).2 (by omega) hi.2

theorem rank_eq :
    finrank ℂ (range (words B C).test) = finrank ℂ (range (relations B C)) :=
  (words B C).rank_eq _ (relations_iff B C)

end FiniteHilbert.Twelve
