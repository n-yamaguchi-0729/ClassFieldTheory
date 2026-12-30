/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeFunctor
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameArithmetic
public import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral

/-! # Finiteness of the tame abelianized fundamental group in the flat case -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

theorem finite_tameAbelian_of_dominant [IsIntegral X] [IsNormal X] [IsDominant p] :
    Finite (RelativeAbelian p p z) := by
  obtain ⟨U, hx, hu, _⟩ := p.exists_smooth_arithmetic_open
  have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
  have : IsAffine U.toScheme := hu
  have := isIntegral_of_isOpenImmersion U.ι
  have : QuasiCompact U.ι := QuasiCompact.of_comp U.ι p
  let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  have hU := isRegular_of_smooth (U.ι ≫ p) inferInstance isRegular_spec_uliftInt
  have := (tame_arithmetic_reciprocity (U.ι ≫ p) y hU).2.2
  exact Finite.of_surjective _
    (surjective_relativeAbelianMap (U.ι ≫ p) p U.ι p hasNumberModel_integer y z)

/-- **Kerz–Schmidt 2.7.** The tame abelianized fundamental group of
a connected, normal, flat arithmetic scheme is finite. -/
theorem finite_tameAbelian [ConnectedSpace X] [IsNormal X] [Flat p] :
    letI := p.arithmetic_locallyNoetherian
    letI := isIntegral_of_isNormal_of_connectedSpace X
    Finite (RelativeAbelian p p z) := by
  have := p.arithmetic_locallyNoetherian
  have := isIntegral_of_isNormal_of_connectedSpace X
  have := p.arithmetic_dominant
  exact finite_tameAbelian_of_dominant p z

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
