import FiniteHilbert.CubicSubstitution
import FiniteHilbert.QuarticLeading

/-!
# The signed covariant only sees the two linear parts and the output determinant
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

open FiniteHilbert.TerminalQuartic (Leading)
local notation "φ" => algebraMap ℂ A.carrier

theorem kill (ha : HasHilbert A H) (hx : x ∈ maximal A ^ 2)
    (hy : y ∈ maximal A) (hz : z ∈ maximal A) : x*y*z = 0 := by
  have h : x*y*z ∈ maximal A ^ 4 := by
    rw [pow_succ,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) hz
  rwa [show maximal A ^ 4 = ⊥ from ha.2.2.1,Ideal.mem_bot] at h

theorem cubic_congr {w : A.carrier} (ha : HasHilbert A H) (hx : Leading (A := A) x u)
    (hy : Leading (A := A) y v) (hz : Leading (A := A) z w) :
    x*y*z = u*v*w := by
  linear_combination kill ha hx.error hy.left hz.left +
    kill ha hy.error hx.right hz.left + kill ha hz.error hx.right hy.right

theorem read_congr (ha : HasHilbert A H) (hx : Leading (A := A) x u)
    (hy : Leading (A := A) y v) (f : Dual ℂ A.carrier) :
    read (A := A) f x y = read (A := A) f u v := by
  ext <;> simp only [read,pow_succ,pow_zero,one_mul,← mul_assoc,cubic_congr ha hx hx hx,
    cubic_congr ha hx hx hy,cubic_congr ha hx hy hy,cubic_congr ha hy hy hy]

def Four.combine (a b : ℂ) (x y : Four) : Four :=
  ⟨a*x.x+b*y.x,a*x.y+b*y.y,a*x.z+b*y.z,a*x.w+b*y.w⟩

theorem combine_tag (a b c d : ℂ) (r s : Four) :
    tag (Four.combine a b r s) (Four.combine c d r s) = (tag r s).times (a*d-b*c) := by
  ext <;> simp only [tag,Four.combine,bracket,Point.times,Q.times] <;> ring

theorem Frame.combine (hf : Frame A f g) (hx : x ∈ maximal A) (hy : y ∈ maximal A)
    (r : Dual ℂ A.carrier) :
    ∃ a b, read (A := A) r x y =
      Four.combine a b (read (A := A) f x y) (read (A := A) g x y) := by
  obtain ⟨a,b,he⟩ := hf.expand r
  have h₂ : x^2*y ∈ maximal A ^ 3 := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 2) hy
  have h₃ : x*y^2 ∈ maximal A ^ 3 := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hx (Ideal.pow_mem_pow hy 2)
  exact ⟨a,b,Four.ext (he _ (Ideal.pow_mem_pow hx 3)) (he _ h₂) (he _ h₃)
    (he _ (Ideal.pow_mem_pow hy 3))⟩

theorem Has.evaluate (h : Has A p) (ha : HasHilbert A H) (hu : u ∈ maximal A)
    (hv : v ∈ maximal A) (r s : Dual ℂ A.carrier) :
    ∃ a b c d l, tag (read (A := A) r u v) (read (A := A) s u v) = p.change a b c d l := by
  obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
  obtain ⟨a,b,hx⟩ := TerminalQuartic.leading hg hu
  obtain ⟨c,d,hy⟩ := TerminalQuartic.leading hg hv
  obtain ⟨q,t,hr⟩ := hf.combine hu hv r
  obtain ⟨i,j,hs⟩ := hf.combine hu hv s
  refine ⟨a,b,c,d,(a*d-b*c)*(q*j-t*i),?_⟩
  rw [hr,hs,combine_tag,read_congr ha hx hy,read_congr ha hx hy,read_change,read_change,
    tag_change,Point.change_times]

end FiniteHilbert.BinaryPencil
