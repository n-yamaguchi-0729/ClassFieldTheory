/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFlatFamily
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFlatOpenFamily
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniRationalPointOpen

/-! # Flatness over the open of nonzero members

This applies also to a linear system with base points. Over a parameter for
which a point of the ambient fibre is missed, the universal hypersurface in
that fibre is an effective Cartier divisor.
-/

public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Stacks.Bertini.FamilyDivisors

variable (D : FamilyDivisors.{u, v})

/-- Parameters for which the universal divisor misses some point of the ambient fibre. -/
@[expose] def nonzeroFibreOpen : D.parameterBase.Opens :=
  have : UniversallyOpen D.parameterBaseMap :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen)
      (AffineSpace.isPullback_map D.toBase).flip
      (inferInstanceAs (UniversallyOpen D.toBase))
  ⟨D.parameterBaseMap '' (D.universalDivisor.support : Set D.parameterSpace)ᶜ,
    D.parameterBaseMap.isOpenMap _ D.universalDivisor.support.isClosed.isOpen_compl⟩

/-- Every field-valued parameter in the open gives a nonzero section. -/
theorem specializedSection_ne_zero_of_mem_nonzeroFibreOpen
    (K : Type u) [Field K] [Algebra D.k K] (a : Fin (Module.finrank D.k D.V) → K)
    (ha : ∀ p : Spec (.of K), D.parameterPoint a p ∈ D.nonzeroFibreOpen) :
    D.specializedSection K a ≠ 0 := by
  let t : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨b, hb, he⟩ := ha t
  obtain ⟨c, hc, _⟩ := Scheme.exists_preimage_of_isPullback
    (D.isPullback_fibreParameterMap K a) b t he
  have hmiss : c ∉ (D.specializedDivisor K a).support := by
    rw [D.specializedDivisor_eq_comap, Scheme.IdealSheafData.support_comap]
    intro hmem
    apply hb
    rw [← hc]
    exact hmem
  intro hzero
  let L := (Scheme.Modules.pullback (D.baseChangeToX K)).obj D.L
  refine Divisors.ne_zero_of_notMem_supportSet_comap L (D.specializedSection K a)
    (𝟙 (D.baseChange K)) (z := c) ?_ ?_
  · rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
    exact hmiss
  rw [hzero, map_zero]

/-- A nonzero member on each geometrically integral ambient fibre makes the
universal divisor flat over this open, without assuming that the system generates. -/
theorem flat_universalFamilyMapOver_nonzeroFibreOpen
    [Smooth D.toBase] [GeometricallyIntegral D.toBase] :
    Flat (D.universalFamilyMapOver D.nonzeroFibreOpen) := by
  let U := D.nonzeroFibreOpen
  have : GeometricallyIntegral D.parameterBaseMap :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (AffineSpace.isPullback_map D.toBase).flip inferInstance
  have hgi : GeometricallyIntegral (D.parameterBaseMap ∣_ U) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (isPullback_morphismRestrict D.parameterBaseMap U).flip inferInstance
  have hf : Flat (D.universalFamilyMap ∣_ U) := by
    rw [universalFamilyMap, morphismRestrict_comp]
    refine D.flat_universalDivisor_restrict_of_fibres_isIntegral U
      (fun u ↦ hgi.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)) ?_
    intro u
    obtain ⟨b, hb, hbase⟩ := u.property
    have hmem : b ∈ D.parameterBaseMap ⁻¹ᵁ U := by
      change D.parameterBaseMap b ∈ U
      rw [hbase]
      exact u.property
    have hfib : (D.parameterBaseMap ∣_ U).base ⟨b, hmem⟩ = u :=
      Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hbase)
    obtain ⟨z, hz⟩ := ((D.parameterBaseMap ∣_ U).range_fiberι u).ge hfib
    refine Divisors.ne_zero_of_notMem_supportSet_comap
      ((Scheme.Modules.pullback D.parameterProjection).obj D.L) D.universalSection _ (z := z) ?_
    rw [Scheme.Hom.comp_apply, hz, Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
    exact hb
  change Flat ((D.universalFamilyMap ⁻¹ᵁ U).ι ≫ D.universalFamilyMap)
  rw [← morphismRestrict_ι]
  infer_instance

end Stacks.Bertini.FamilyDivisors

end
