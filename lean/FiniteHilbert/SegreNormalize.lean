import FiniteHilbert.SegreCoordinates
import FiniteHilbert.SegreTwelve

/-! Normalizing the eigenvalues of the twelve records. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {x y z : ℂ} {L M : Blocks ℂ}

def Classified (L : Blocks ℂ) : Prop := ∃ i, Match L (table i)

theorem Classified.of_perm (p : L.Perm M) (h : Classified M) : Classified L := by
  obtain ⟨i,a,b,c,d,hd,ha,hm⟩ := h
  exact ⟨i,a,b,c,d,hd,fun x hx ↦ ha x (p.mem_iff.mp hx),(p.map _).trans hm⟩

theorem class_0 (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) :
    Classified [(x,2),(y,1),(z,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,hz,ux,uy,uz⟩ := to_three h k l
  exact ⟨0,a,b,c,d,hd,by simp [Avoids,hx,hy,hz],by simp [moved,table,ux,uy,uz]⟩

theorem class_1 (h : x ≠ y) :
    Classified [(x,3),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨1,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_2 (h : x ≠ y) :
    Classified [(x,2),(y,2)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨2,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_3 (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) :
    Classified [(x,1),(x,1),(y,1),(z,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,hz,ux,uy,uz⟩ := to_three h k l
  exact ⟨3,a,b,c,d,hd,by simp [Avoids,hx,hy,hz],by simp [moved,table,ux,uy,uz]⟩

theorem class_4 (x : ℂ) :
    Classified [(x,4)] := by
  obtain ⟨a,b,c,d,hd,hx,ux⟩ := to_one x
  exact ⟨4,a,b,c,d,hd,by simp [Avoids,hx],by simp [moved,table,ux]⟩

theorem class_5 (h : x ≠ y) :
    Classified [(x,2),(x,1),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨5,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_6 (h : x ≠ y) :
    Classified [(x,2),(y,1),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨6,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_7 (x : ℂ) :
    Classified [(x,3),(x,1)] := by
  obtain ⟨a,b,c,d,hd,hx,ux⟩ := to_one x
  exact ⟨7,a,b,c,d,hd,by simp [Avoids,hx],by simp [moved,table,ux]⟩

theorem class_8 (h : x ≠ y) :
    Classified [(x,1),(x,1),(y,1),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨8,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_9 (h : x ≠ y) :
    Classified [(x,1),(x,1),(x,1),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨9,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_10 (x : ℂ) :
    Classified [(x,2),(x,2)] := by
  obtain ⟨a,b,c,d,hd,hx,ux⟩ := to_one x
  exact ⟨10,a,b,c,d,hd,by simp [Avoids,hx],by simp [moved,table,ux]⟩

theorem class_11 (x : ℂ) :
    Classified [(x,2),(x,1),(x,1)] := by
  obtain ⟨a,b,c,d,hd,hx,ux⟩ := to_one x
  exact ⟨11,a,b,c,d,hd,by simp [Avoids,hx],by simp [moved,table,ux]⟩

end FiniteHilbert.Segre.Four
