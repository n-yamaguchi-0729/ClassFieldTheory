/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticRegular
public import Nyll.SchemeTheory.Morphisms.GenericSmooth
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.Etale.NeighborhoodStalkFiber
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular

/-! # Regularity of the integer scheme and generic arithmetic charts -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))

theorem Scheme.Hom.arithmetic_dimension_le_one [LocallyQuasiFinite p] :
    topologicalKrullDim X ≤ 1 := by
  apply le_trans (Topology.topologicalKrullDim_le_of_continuous_of_specializes_injective
    p.base p.base.hom.continuous fun _ _ h he => p.eq_of_specializes h he)
  change topologicalKrullDim (PrimeSpectrum (ULift.{u} ℤ)) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_of_ringEquiv ULift.ringEquiv]
  exact Ring.krullDimLE_iff.mp inferInstance

theorem isRegular_spec_uliftInt : IsRegular (Spec (.of (ULift.{u} ℤ))) := by
  have := isNoetherianRing_uliftInt.{u}
  have : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    IsPrincipalIdealRing.of_surjective ULift.ringEquiv.symm ULift.ringEquiv.symm.surjective
  have : IsNormal (Spec (.of (ULift.{u} ℤ))) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  exact isRegular_of_isNormal_of_topologicalKrullDim_le_one _
    (Scheme.Hom.arithmetic_dimension_le_one (𝟙 _))

/-- Any dominant integral scheme locally of finite type over the integers
has an affine neighbourhood of its generic point smooth over the integers. -/
theorem Scheme.Hom.exists_smooth_arithmetic_open [IsIntegral X]
    [LocallyOfFiniteType p] [IsDominant p] :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ IsAffineOpen U ∧ Smooth (U.ι ≫ p) := by
  have := isNoetherianRing_uliftInt.{u}
  have := Scheme.Hom.arithmetic_generic_charZero (𝟙 (Spec (.of (ULift.{u} ℤ))))
  obtain ⟨U, hu, hx, h⟩ := exists_isAffineOpen_mem_and_subset
    p.genericPoint_mem_smoothLocus_of_perfect_generic
  refine ⟨U, hx, hu, ?_⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ => h x.property

end AlgebraicGeometry
