/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FibrationImage
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.FamilyKernel
public import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # The abelian kernel of a smooth proper curve family over a finite field -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω Λ : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω] [Field Λ]
    [IsSepClosed Λ] {Y S : Scheme.{u}} [ConnectedSpace Y] [ConnectedSpace S]
    (r : S ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (y : Spec (.of Ω) ⟶ Y) (b : Spec (.of Λ) ⟶ S)

include r in
/-- Apply finiteness over a single closed point of the base. -/
theorem finite_abelian_kernel_curve_family :
    Finite (abelianFundamentalGroupHom y f b).toMonoidHom.ker := by
  have := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨a, _, ha⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := S))
    isClosed_univ.isLocallyClosed
  have : Finite (S.residueField a) := r.finite_residueField_of_closed ⟨a, ha⟩
  exact Curves.finite_abelian_kernel_of_finite_residue f y b a

end HigherDimensionalClassFieldTheory.Wiesend
