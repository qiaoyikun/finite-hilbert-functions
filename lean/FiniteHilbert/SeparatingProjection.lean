import FiniteHilbert.ProjectionDimension

/-!
# Separating coordinates in dimension at most m

Project all scalar multiples of differences with finite fibres.
A nonzero difference in the kernel would put an entire line in
one fibre. Hence 2m+1 rational rows suffice to separate points.
-/

noncomputable section
open HilbertModality HilbertModality.Fibers
namespace FiniteHilbert.Projection

variable {ι κ : Type} [Fintype ι] {S : Set (ι → ℂ)} {m : ℕ}

def square (S : Set (ι → ℂ)) := overSet (fun _ : ι → ℂ ↦ S) S

theorem square_graph (hs : ConstructibleSet S) :
    ConstructibleSet (graph (fun _ : ι → ℂ ↦ S)) :=
  hs.preimage (f := fun z : ι ⊕ ι → ℂ ↦ z ∘ Sum.inr) (fun _ ↦ PolyOn.coord id _)

theorem square_def (hs : ConstructibleSet S) : ConstructibleSet (square S) :=
  over_def (square_graph hs) hs

theorem square_dim (hs : ConstructibleSet S) (hd : affineDim S ≤ natDim m) :
    affineDim (square S) ≤ natDim (2*m) := by
  rw [two_mul,natDim_add]
  exact ((decomposition _ (square_graph hs)).upper
    (S := S) (fun _ _ ↦ hd)).trans (add_le_add hd le_rfl)

def difference (z : (ι ⊕ ι) ⊕ Unit → ℂ) (i : ι) :=
  z (.inr ()) * (z (.inl (.inl i)) - z (.inl (.inr i)))

omit [Fintype ι] in
theorem difference_poly (i : ι) : PolyOn id (fun z ↦ difference z i) :=
  (PolyOn.coord id (Sum.inr () : (ι ⊕ ι) ⊕ Unit)).mul
    ((PolyOn.coord id (Sum.inl (.inl i) : (ι ⊕ ι) ⊕ Unit)).sub
      (PolyOn.coord id (Sum.inl (.inr i) : (ι ⊕ ι) ⊕ Unit)))

def secants (S : Set (ι → ℂ)) :=
  difference '' {z : (ι ⊕ ι) ⊕ Unit → ℂ | z ∘ Sum.inl ∈ square S}

theorem secants_def (hs : ConstructibleSet S) : ConstructibleSet (secants S) :=
  ((square_def hs).preimage (f := fun z : (ι ⊕ ι) ⊕ Unit → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _)).image difference_poly

theorem secants_dim (hs : ConstructibleSet S) (hd : affineDim S ≤ natDim m) :
    affineDim (secants S) ≤ natDim (2*m+1) := by
  unfold secants
  refine (affineDim_polynomial_image _ difference_poly).trans ?_
  rw [affineDim_product,Fintype.card_unit,natDim_add]
  exact add_le_add (square_dim hs hd) le_rfl

omit [Fintype ι] in
theorem smul_sub_mem {x y : ι → ℂ} (hx : x ∈ S) (hy : y ∈ S) (t : ℂ) :
    t • (x-y) ∈ secants S :=
  ⟨Sum.elim (Sum.elim x y) (fun _ ↦ t),⟨hx,hy⟩,rfl⟩

theorem separates_of_finite {P : κ → ι → ℚ} (hf : FiniteFibres (values P) (secants S)) :
    Set.InjOn (values P) S := by
  intro x hx y hy he
  by_contra h
  have hi := Set.infinite_range_of_injective (smul_left_injective ℂ (sub_ne_zero.mpr h))
  apply hi
  refine (hf 0).subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨smul_sub_mem hx hy t,by rw [values_smul,values_sub,he,sub_self,smul_zero]⟩

theorem separating_projection (hs : ConstructibleSet S) (hd : affineDim S ≤ natDim m) :
    ∃ P : Fin (2*m+1) → ι → ℚ, Set.InjOn (values P) S := by
  obtain ⟨P,hP⟩ := (finite_projection_iff (secants_def hs) _).mp (secants_dim hs hd)
  exact ⟨P,separates_of_finite hP⟩

end FiniteHilbert.Projection
