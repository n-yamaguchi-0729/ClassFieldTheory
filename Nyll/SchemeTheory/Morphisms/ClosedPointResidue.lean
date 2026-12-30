/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.Finite.Basic

/-! # Finite residue extensions at closed points -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The field extension defining the multiplicity at a closed point is finite. -/
theorem Scheme.Hom.finite_residueFieldMap_of_closed (f : X ⟶ Y)
    [JacobsonSpace Y] [LocallyOfFiniteType f] (x : closedPoints X) :
    (f.residueFieldMap x.val).hom.Finite := by
  have : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  have : IsFinite (Spec.map (f.residueFieldMap x.val) ≫ Y.fromSpecResidueField (f x.val)) := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  exact (IsFinite.SpecMap_iff _).mp (IsFinite.of_comp _ (Y.fromSpecResidueField (f x.val)))

/-- The residue degree at a closed point is positive. -/
theorem Scheme.Hom.residueDegree_pos_of_closed (f : X ⟶ Y)
    [JacobsonSpace Y] [LocallyOfFiniteType f] (x : closedPoints X) :
    0 < f.residueDegree x.val := by
  let := (f.residueFieldMap x.val).hom.toAlgebra
  have : Module.Finite (Y.residueField (f x.val)) (X.residueField x.val) :=
    f.finite_residueFieldMap_of_closed x
  exact Module.finrank_pos

/-- A closed point of a scheme locally of finite type over a finite field
has a finite residue field. -/
theorem Scheme.Hom.finite_residueField_of_closed {k : Type u} [Field k] [Finite k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : closedPoints X) :
    Finite (X.residueField x.val) := by
  let p := f x.val
  let := (f.residueFieldMap x.val).hom.toAlgebra
  have : Finite ((Spec (.of k)).residueField p) :=
    Finite.of_equiv k (Scheme.Spec.residueFieldIsoOfField p).commRingCatIsoToRingEquiv.symm.toEquiv
  have : Module.Finite ((Spec (.of k)).residueField p) (X.residueField x.val) :=
    f.finite_residueFieldMap_of_closed x
  exact Module.finite_of_finite ((Spec (.of k)).residueField p)

/-- Relative residue degrees give the exponent in the norm of a closed point. -/
theorem Scheme.Hom.card_residueField_pow (f : X ⟶ Y) (x : X) [Finite (X.residueField x)] :
    Nat.card (X.residueField x) = Nat.card (Y.residueField (f x)) ^ f.residueDegree x := by
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) := Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank

end AlgebraicGeometry
