/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PointDensity

/-! # Finite-field-valued points on arithmetic schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {E : Type u} [Field E] [Finite E] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsSeparated p]

private theorem finite_to_field {R : Type u} [CommRing R] (f : R →+* E) : f.Finite := by
  let : Algebra R E := f.toAlgebra
  exact RingHom.finite_algebraMap.mpr .of_finite

include p in
omit [LocallyOfFiniteType p] in
theorem isFinite_fieldPoint (x : Spec (.of E) ⟶ X) : IsFinite x := by
  let : Algebra (ULift.{u} ℤ) E := (Spec.preimage (x ≫ p)).hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) E)) = x ≫ p :=
    Spec.map_preimage _
  have : IsFinite (x ≫ p) := he ▸
    (IsFinite.SpecMap_iff _).2 (finite_to_field (algebraMap (ULift.{u} ℤ) E))
  exact IsFinite.of_comp x p

omit [IsSeparated p] in
theorem artin_fieldPoint {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsIntegral X]
    (z : Spec (.of Ω) ⟶ X) (x : Spec (.of E) ⟶ X) [LocallyOfFiniteType x] :
    let := p.arithmetic_jacobson
    artin p z (ZeroCycle.fieldPoint x) = Additive.ofMul (fieldPointFrobenius z x) := by
  intro jac
  let y := ξ E (SeparableClosure E)
  unfold ZeroCycle.fieldPoint
  apply Additive.toMul.injective
  rw [← artin_push (x ≫ p) y p z x, artin_geometric (x ≫ p) y (𝟙 _),
    ZeroCycle.spectrumPoint, HigherDimensionalClassFieldTheory.artin_point,
    closedPointFrobenius_spec]
  change abelianFundamentalGroupHom y x z (fieldPointFrobenius y (E := E) (𝟙 _)) =
    fieldPointFrobenius z x
  rw [fieldPointFrobenius_map, Category.id_comp]

variable [QuasiCompact p]

/-- A point with the multiplicity of its field extension. -/
def fieldClass (x : Spec (.of E) ⟶ X) : Classes p :=
  let := p.arithmetic_jacobson
  let := isFinite_fieldPoint p x
  cycles p (ZeroCycle.fieldPoint x)

theorem fieldClass_fromSpecResidueField (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    fieldClass p (E := X.residueField x.val) (X.fromSpecResidueField x.val) =
      cycles p (ZeroCycle.point x) := by
  have := p.arithmetic_jacobson
  exact congrArg (cycles p) (ZeroCycle.fieldPoint_fromSpecResidueField x)

theorem reciprocity_fieldClass {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsIntegral X]
    (z : Spec (.of Ω) ⟶ X) (x : Spec (.of E) ⟶ X) :
    reciprocity p z (fieldClass p x) = Additive.ofMul (fieldPointFrobenius z x) := by
  have := p.arithmetic_jacobson
  have := isFinite_fieldPoint p x
  exact (reciprocity_cycles p z _).trans (artin_fieldPoint p z x)

variable {Y : Scheme.{u}} (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    [IsSeparated q] [QuasiCompact q] (f : X ⟶ Y)

theorem mapClasses_fieldClass [LocallyOfFiniteType f] (x : Spec (.of E) ⟶ X) :
    mapClasses p q f (fieldClass p x) = fieldClass q (x ≫ f) := by
  have := p.arithmetic_jacobson
  have := q.arithmetic_jacobson
  have := isFinite_fieldPoint p x
  rw [fieldClass, fieldClass, mapClasses_cycles]
  exact congrArg (cycles q) (ZeroCycle.fieldPoint_comp x f).symm

theorem push_fieldClass [IsFinite f] (x : Spec (.of E) ⟶ X) :
    push p q f (fieldClass p x) = fieldClass q (x ≫ f) := by
  have := p.arithmetic_jacobson
  have := q.arithmetic_jacobson
  have := isFinite_fieldPoint p x
  rw [fieldClass, fieldClass, push_cycles]
  exact congrArg (cycles q) (ZeroCycle.fieldPoint_comp x f).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
