import FiniteHilbert.QuarticLeading
import FiniteHilbert.ScalarProducts

/-!
# Reading the five coefficients in an arbitrary radical basis

Pick one scalar coordinate of a fourfold product. The resulting
quartic comes from a two by two substitution and a scalar.
Conversely a suitable coordinate recovers the original quartic.
-/

noncomputable section
open HilbertModality HilbertModality.Binary FiniteHilbert.ScalarTail
namespace FiniteHilbert.TerminalQuartic

variable {A : LocalModel} {q : Q} {x y z : A.carrier}

theorem Values.line (h : Values (A := A) x y z q) (ha : HasHilbert A H)
    (g : Gen A x y) : z ∈ maximal A ^ 4 ∧ z ≠ 0 := by
  obtain ⟨u,v,hg,hu⟩ := Quartic.fourth g (e := 4) ha.2.2.1 ha.2.1 le_rfl
  obtain ⟨a,b,c,d,hv⟩ := h.evaluate ha g hg.left hg.left
  have hn : u^4 ≠ 0 := fun he ↦ hu (he.symm ▸ Ideal.zero_mem _)
  have hh := hv.h₀
  let s := (q.change a b c d).a
  have hs : s ≠ 0 := by
    intro he
    apply hn
    rw [hh,show (q.change a b c d).a = 0 from he,map_zero,zero_mul]
  have hz : algebraMap ℂ A.carrier s⁻¹ * u^4 = z := by
    rw [hh,← mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,one_mul]
  refine ⟨hz ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hg.left 4),?_⟩
  exact fun he ↦ hn (by rw [hh,he,mul_zero])

variable {m : ℕ} {β : Law m} {f : Vec m →ₗ[ℂ] A.carrier}

def extract (β : Law m) (u v : Vec m) (i : Fin m) (l : ℂ) : Q :=
  ⟨quad β u u u u i*l,quad β u u u v i*l,quad β u u v v i*l,
   quad β u v v v i*l,quad β v v v v i*l⟩

theorem extract_eq (hi : Function.Injective f)
    (hm : ∀ u v, f (β u v) = f u * f v) {u v w : Vec m}
    (h : Values (A := A) (f u) (f v) (f w) q) (i : Fin m) (l : ℂ) :
    extract β u v i l = q.times (w i*l) := by
  have he (a b c d : Vec m) : f (quad β a b c d) = f a * f b * f c * f d := by
    rw [quad,hm,hm,hm,mul_assoc]
    ring
  have hh (r : Vec m) (s : ℂ) (h : f r = algebraMap ℂ A.carrier s*f w) :
      r i*l = s*(w i*l) := by
    have hr : r = s • w := hi (by rw [map_smul,Algebra.smul_def,h])
    rw [hr,Pi.smul_apply,smul_eq_mul,mul_assoc]
  ext <;> simp only [extract,Q.times] <;> apply hh <;> rw [he]
  · simpa only [pow_succ,pow_zero,one_mul] using h.h₀
  · simpa only [pow_succ,pow_zero,one_mul] using h.h₁
  · simpa only [sq,mul_assoc] using h.h₂
  · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h.h₃
  simpa only [pow_succ,pow_zero,one_mul] using h.h₄


theorem read (ha : HasHilbert A H) (h : Has A q) (hm : ModelsLaw A β) :
    (∃ u v i l, extract β u v i l = q) ∧
    ∀ u v i l, ∃ a b c d r, extract β u v i l = (q.change a b c d).times r := by
  obtain ⟨x,y,z,g,h₀,h₁,h₂,h₃,h₄⟩ := h
  have hw : Values (A := A) x y z q := ⟨h₀,h₁,h₂,h₃,h₄⟩
  obtain ⟨hz,hz'⟩ := hw.line ha g
  obtain ⟨f,hi,hr,hf⟩ := hm
  have hh (t : A.carrier) : t ∈ LinearMap.range f ↔ t ∈ maximal A := by
    rw [hr,powerSpace,pow_one]
    rfl
  obtain ⟨u,rfl⟩ := (hh x).mpr g.left
  obtain ⟨v,rfl⟩ := (hh y).mpr g.right
  obtain ⟨w,rfl⟩ := (hh z).mpr (Ideal.pow_le_self (by decide : (4 : ℕ) ≠ 0) hz)
  have hn : w ≠ 0 := fun he ↦ hz' (he ▸ map_zero f)
  obtain ⟨i,he⟩ := Function.ne_iff.mp hn
  change w i ≠ 0 at he
  constructor
  · refine ⟨u,v,i,(w i)⁻¹,?_⟩
    rw [extract_eq hi hf hw,mul_inv_cancel₀ he]
    simp [Q.times]
  intro u' v' j l
  obtain ⟨a,b,c,d,hv⟩ := hw.evaluate ha g ((hh _).mp ⟨u',rfl⟩) ((hh _).mp ⟨v',rfl⟩)
  exact ⟨a,b,c,d,_,extract_eq hi hf hv j l⟩

end FiniteHilbert.TerminalQuartic
