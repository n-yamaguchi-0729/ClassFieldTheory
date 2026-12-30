/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianFibreKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ClassFieldTheory
public import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # The abelian kernel of a smooth proper curve family with a finite residue field -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Curves

variable {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ]
    [IsSepClosed Λ] {Y S : Scheme.{u}} [ConnectedSpace Y] [ConnectedSpace S]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (y : Spec (.of Ω) ⟶ Y) (b : Spec (.of Λ) ⟶ S)

/-- Apply finiteness over a single closed point of the base. -/
theorem finite_abelian_kernel_of_finite_residue
    (a : S) [Finite (S.residueField a)] :
    Finite (abelianFundamentalGroupHom y f b).toMonoidHom.ker := by
  let w := S.fromSpecResidueField a
  let q := Limits.pullback.snd f w
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : SmoothOfRelativeDimension 1 q := by unfold q; infer_instance
  have : Smooth q := by unfold q; infer_instance
  have : IsProper q := by unfold q; infer_instance
  have : GeometricallyConnected q := by unfold q; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace q
  have := quasiSeparatedSpace_of_quasiSeparated q
  have := Smooth.geometricallyIntegral_of_geometricallyConnected q
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have := SmoothOfRelativeDimension.isCurve (k := S.residueField a) q
  apply finite_abelianFundamentalGroupHom_ker_of_fibre (k := S.residueField a) f y b w q _
    (IsPullback.of_hasPullback f w)
  intro L _ _ z
  exact (isClassFieldTheory (k := S.residueField a) q z).finite_ker

end HigherDimensionalClassFieldTheory.Curves
