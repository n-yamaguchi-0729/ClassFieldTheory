/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.SmoothAbove

/-! # General sections smooth over a finite set of points -/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ImmersionEvaluationSurjective

namespace Stacks.Bertini.FamilyDivisors

private theorem smoothAt_of_isPullback_of_mem_smoothLocus
    {Y Y' Z Z' : Scheme.{u}} {c : Y' ⟶ Y} {g : Y ⟶ Z} {p : Y' ⟶ Z'} {t : Z' ⟶ Z}
    [LocallyOfFinitePresentation g] (sq : IsPullback c p g t) (z : Y')
    (hz : c z ∈ g.smoothLocus) : InfinitesimalLifting.SmoothAt p z := by
  let U := g.smoothLocus
  have hsm : Smooth (U.ι ≫ g) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    exact fun x _ ↦ x.property
  have hs : Smooth ((c ⁻¹ᵁ U).ι ≫ p) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_morphismRestrict c U).paste_vert sq) hsm
  exact InfinitesimalLifting.smoothAt_of_smooth_comp _ _ hs ⟨z, hz⟩

variable (D : FamilyDivisors.{u, u}) [Smooth D.toBase]

/-- Smoothness of the universal family above a given subset implies smoothness
of every specialization at points mapping into that subset. -/
theorem smoothAt_specializedDivisor_of_universal {S : Set D.X}
    (U : D.parameterBase.Opens)
    (hu : ∀ y : D.universalDivisorScheme, D.universalFamilyMap y ∈ U →
      (D.universalDivisor.subschemeι ≫ D.parameterProjection) y ∈ S →
        y ∈ D.universalFamilyMap.smoothLocus)
    (K : Type u) [Field K] [Algebra D.k K] (a : Fin (Module.finrank D.k D.V) → K)
    (ha : ∀ p : Spec (.of K), D.parameterPoint a p ∈ U)
    (z : (D.specializedDivisor K a).subscheme)
    (hz : ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToX K) z ∈ S) :
    InfinitesimalLifting.SmoothAt ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K)
      z := by
  obtain ⟨c, hc⟩ := D.exists_isPullback_specializedDivisor K a
  have sq : IsPullback c ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K)
      D.universalFamilyMap (D.parameterPoint a) :=
    hc.paste_vert (D.isPullback_fibreParameterMap K a)
  refine smoothAt_of_isPullback_of_mem_smoothLocus sq z (hu (c z) ?_ ?_)
  · rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact ha _
  rw [← Scheme.Hom.comp_apply, ← Category.assoc, hc.w, Category.assoc,
    D.fibreParameterMap_comp_parameterProjection]
  exact hz

variable [IsProper D.toBase] [GeometricallyIntegral D.toBase]

/-- For finitely many prescribed points, choosing a nonzero jet separately at
each point suffices to obtain one nonempty open of good parameters. -/
theorem exists_open_smooth_above_finite [PerfectField D.k]
    {S : Set D.X} (hS : S.Finite) (hne : S.Nonempty)
    (hc : ∀ x ∈ S, IsClosed ({x} : Set D.X))
    (hj : ∀ x ∈ S, ∃ v : D.V, (D.L.presheaf.Γgerm x).hom (D.sectionOf v) ∉ maximalSqSmul D.L x) :
    ∃ U : D.parameterBase.Opens, U.carrier.Nonempty ∧ U ≤ D.nonzeroFibreOpen ∧
      ∀ y : D.universalDivisorScheme, D.universalFamilyMap y ∈ U →
        (D.universalDivisor.subschemeι ≫ D.parameterProjection) y ∈ S →
          y ∈ D.universalFamilyMap.smoothLocus := by
  classical
  let _ := hS.fintype
  choose v hv using fun x : S ↦ hj x x.property
  choose U hU hle hu using fun x : S ↦
    D.exists_open_smooth_above x (hc x x.property) (v x) (hv x)
  let V := Finset.univ.image U
  have hV : ∀ W ∈ V, (W : Set D.parameterBase).Nonempty := by
    intro W hW
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hW
    exact hU x
  have hl (x : S) : V.inf id ≤ U x := Finset.inf_le (Finset.mem_image_of_mem U
    (Finset.mem_univ x))
  obtain ⟨x, hx⟩ := hne
  refine ⟨_, D.nonempty_finsetInf_parameterBase V hV, (hl ⟨x, hx⟩).trans (hle _), ?_⟩
  intro y hy h
  exact hu ⟨_, h⟩ y (hl ⟨_, h⟩ hy) rfl

end Stacks.Bertini.FamilyDivisors
