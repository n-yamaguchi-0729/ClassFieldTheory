/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Divisors.AmpleSection
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGenericMember

import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange

/-! # Geometric connectedness in a linear system

Over every extension of the ground field, the line bundle of the specialized
divisor is ample. If the ambient variety is smooth, proper, geometrically
integral and of dimension at least two, each specialized divisor is geometrically
connected, regardless of whether its defining section is zero.
-/

public section

universe u v

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

open scoped Scheme.Modules

variable (D : Stacks.Bertini.FamilyDivisors.{u, v}) (K : Type u) [Field K] [Algebra D.k K]

/-- The line bundle on the extended variety in which the specialized section takes
values is ample. Invertibility follows from `Stacks.Divisors.pullback_isInvertible`. -/
theorem isAmple_specializedDivisor_module (hL : Scheme.Modules.IsAmple D.X D.L) :
    Scheme.Modules.IsAmple (D.baseChange K)
      ((Scheme.Modules.pullback (D.baseChangeToX K)).obj D.L) := by
  have : IsAffineHom (D.baseChangeToX K) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (D.isPullback_baseChange K).flip inferInstance
  have : CompactSpace D.X := hL.compactSpace
  have : CompactSpace (D.baseChange K) :=
    QuasiCompact.compactSpace_of_compactSpace (D.baseChangeToX K)
  exact Scheme.Modules.isAmple_pullback_of_isAffineHom (D.baseChangeToX K) D.L hL

/-- Every member of an ample linear system on a smooth proper geometrically integral
variety of dimension at least two is geometrically connected, even after specializing
the parameters over an extension field. -/
theorem geometricallyConnected_specializedDivisor
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyIntegral D.toBase]
    (hL : Scheme.Modules.IsAmple D.X D.L) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim D.X)
    (a : Fin (Module.finrank D.k D.V) → K) :
    GeometricallyConnected ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K) := by
  have : Smooth (D.baseChangeToSpec K) :=
    MorphismProperty.of_isPullback (P := @Smooth) (D.isPullback_baseChange K) inferInstance
  have : IsProper (D.baseChangeToSpec K) :=
    MorphismProperty.of_isPullback (P := @IsProper) (D.isPullback_baseChange K) inferInstance
  have : GeometricallyIntegral (D.baseChangeToSpec K) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (D.isPullback_baseChange K) inferInstance
  have hd : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.baseChange K) :=
    hdim.trans_eq (topologicalKrullDim_baseChange D.k K (D.baseChangeToX K)
      (D.baseChangeToSpec K) D.toBase (D.isPullback_baseChange K)).symm
  exact geometricallyConnected_zeroScheme_of_smooth_of_isAmple (D.baseChangeToSpec K)
    ((Scheme.Modules.pullback (D.baseChangeToX K)).obj D.L)
    (isAmple_specializedDivisor_module D K hL) hd (D.specializedSection K a)

end AlgebraicGeometry
