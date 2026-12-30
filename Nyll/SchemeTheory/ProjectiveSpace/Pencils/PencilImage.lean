/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveFibration

/-! # The common open on a surface after restricting a pencil -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace PointedCurveFibration

variable {p : X ⟶ Spec (.of k)} (F : PointedCurveFibration p)

/-- The part of the surface identified with the common open after
restriction of the pencil to `O`. -/
noncomputable def openImage (O : F.W.Opens) : X.Opens :=
  have := F.open_target
  ⟨(F.e ≫ F.i).base '' ((F.e ≫ F.π).base ⁻¹' (O : Set F.W)),
    (F.e ≫ F.i).isOpenEmbedding.isOpenMap _ (O.isOpen.preimage (F.e ≫ F.π).continuous)⟩

/-- Membership is witnessed by a parameter in the chosen open and a point over it. -/
theorem mem_openImage_iff (O : F.W.Opens) (x : X) :
    x ∈ F.openImage O ↔ ∃ z : F.U, F.π (F.e z) ∈ O ∧ F.i (F.e z) = x := Iff.rfl

/-- Every nonempty base open gives a nonempty open of the surface. -/
theorem openImage_nonempty (O : F.W.Opens) (hO : O.carrier.Nonempty) :
    (F.openImage O).carrier.Nonempty := by
  obtain ⟨w, hw⟩ := hO
  have hn : (F.π.base ⁻¹' (O : Set F.W)).Nonempty := by
    refine ⟨F.σ w, ?_⟩
    change F.π (F.σ w) ∈ O
    rw [← Scheme.Hom.comp_apply, F.section_comp]
    exact hw
  have := F.dense_source
  obtain ⟨u, hu⟩ := F.e.denseRange.exists_mem_open (O.isOpen.preimage F.π.continuous) hn
  exact ⟨F.i (F.e u), (F.mem_openImage_iff _ _).2 ⟨u, hu, rfl⟩⟩

/-- The open on the surface really is an open of the restricted curve
family, compatibly with the given map to the surface. The pullback order is
chosen so that its target is the total space of `F.restrict O` whenever `O` is
nonempty and affine. -/
theorem exists_isOpenImmersion_openImage (O : F.W.Opens) :
    ∃ j : (F.openImage O).toScheme ⟶ pullback O.ι F.π,
      IsOpenImmersion j ∧ j ≫ pullback.snd O.ι F.π ≫ F.i = (F.openImage O).ι := by
  let V := F.openImage O
  have := F.open_source
  have := F.open_target
  have hr : Set.range V.ι.base ⊆ Set.range (F.e ≫ F.i).base := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    obtain ⟨z, -, hz⟩ := (F.mem_openImage_iff O x).1 hx
    exact ⟨z, hz⟩
  let a := IsOpenImmersion.lift (F.e ≫ F.i) V.ι hr
  have ha : a ≫ F.e ≫ F.i = V.ι := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (a ≫ F.e ≫ F.i) := by rw [ha]; infer_instance
  have : IsOpenImmersion a := IsOpenImmersion.of_comp a (F.e ≫ F.i)
  have hπ : Set.range (a ≫ F.e).base ⊆ Set.range (pullback.snd O.ι F.π).base := by
    rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz, he⟩ := (F.mem_openImage_iff O _).1 (show V.ι x ∈ V from x.property)
    have he' : z = a x := by
      apply (F.e ≫ F.i).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ha]
      exact he
    subst z
    exact hz
  let j := IsOpenImmersion.lift (pullback.snd O.ι F.π) (a ≫ F.e) hπ
  have hj : j ≫ pullback.snd O.ι F.π = a ≫ F.e := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (j ≫ pullback.snd O.ι F.π) := by rw [hj]; infer_instance
  refine ⟨j, IsOpenImmersion.of_comp j (pullback.snd O.ι F.π), ?_⟩
  rw [← Category.assoc, hj, Category.assoc, ha]

end PointedCurveFibration

end AlgebraicGeometry
