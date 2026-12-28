import FiniteHilbert.SupportDrop

/-! A projective section of a permitted label map on its image. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem reverse_move {a b c d t : ℂ} (hd : a*d-b*c ≠ 0) (ht : a+b*t ≠ 0) :
    d + -b*move a b c d t ≠ 0 ∧ move d (-b) (-c) a (move a b c d t) = t := by
  have hp : d + -b*move a b c d t = (a*d-b*c)/(a+b*t) := by
    unfold move
    field_simp
    ring
  refine ⟨by rw [hp]; exact div_ne_zero hd ht, ?_⟩
  change (-c+a*move a b c d t)/(d + -b*move a b c d t) = t
  rw [hp,div_eq_iff (div_ne_zero hd ht), move]
  field_simp
  ring

theorem Allowed.section_on (hf : Allowed L f) (hne : (rootsOf L).Nonempty) :
    ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧ ∀ s ∈ rootsOf L,
      a+b*f s ≠ 0 ∧ move a b c d (f s) ∈ rootsOf L ∧ f (move a b c d (f s)) = f s := by
  rcases hf with ⟨a,b,c,d,hd,hp,rfl⟩ | hex
  · refine ⟨d,-b,-c,a,by simpa only [neg_mul_neg,mul_comm d a] using hd,fun s hs ↦ ?_⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨hn,hi⟩ := reverse_move hd (hp z hz)
    rw [hi]
    exact ⟨hn, in_support hz,rfl⟩
  obtain ⟨s,hs⟩ := hne
  by_cases ht : ∀ t ∈ rootsOf L, f t = f s
  · refine ⟨1,0,s-f s,1,by simp,fun z hz ↦ ?_⟩
    simp [ht z hz, move, hs]
  push_neg at ht
  obtain ⟨t,ht,hne⟩ := ht
  let g := move (f t-f s) 0 (s*f t-t*f s) (t-s)
  have hd := sub_ne_zero.mpr hne
  have hs' : g (f s) = s := by
    simp only [g,move,zero_mul,add_zero,div_eq_iff hd]
    ring
  have ht' : g (f t) = t := by
    simp only [g,move,zero_mul,add_zero,div_eq_iff hd]
    ring
  refine ⟨f t-f s,0,s*f t-t*f s,t-s,by
    simpa using mul_ne_zero hd (sub_ne_zero.mpr (ne_of_apply_ne f hne)),fun z _ ↦ ?_⟩
  refine ⟨by simpa using hd,?_⟩
  change g (f z) ∈ rootsOf L ∧ f (g (f z)) = f z
  have h : f z = f s ∨ f z = f t := by
    obtain ⟨a,b,c,rfl⟩ := hex
    simp only [BinaryForms.exception] at hne ⊢
    split_ifs at hne ⊢ <;> simp_all
  rcases h with h | h
  · rw [h,hs']
    exact ⟨hs,rfl⟩
  rw [h,ht']
  exact ⟨ht,rfl⟩

end FiniteHilbert.Segre.Collision
