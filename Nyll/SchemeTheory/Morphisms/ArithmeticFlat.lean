/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField

/-! # The generic point of a flat integral arithmetic scheme -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

/-- The generic point of the integer scheme is not a closed point. -/
theorem not_isClosed_generic_integer :
    ¬ IsClosed ({genericPoint (Spec (.of (ULift.{u} ℤ)))} :
      Set (Spec (.of (ULift.{u} ℤ)))) := by
  intro hc
  let S := Spec (.of (ULift.{u} ℤ))
  obtain ⟨k, _, _, c, _⟩ := Scheme.Hom.exists_vertical_structure (𝟙 S) hc
  let b := specULiftZIsTerminal.from (Spec (.of (ULift.{u} ℚ)))
  obtain ⟨φ, _⟩ := Spec.homEquiv.symm.surjective (b ≫ c)
  have : CharZero k := ((ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).toRingHom.comp φ.hom).charZero
  exact not_finite k

omit [LocallyOfFiniteType p] in
theorem Scheme.Hom.arithmetic_dominant [Nonempty X] [Flat p] : IsDominant p := by
  let x := Classical.arbitrary X
  obtain ⟨y, _, he⟩ := Flat.generalizingMap p (genericPoint_specializes (p x))
  rw [isDominant_iff, DenseRange]
  apply Dense.mono _ (show Dense ({genericPoint (Spec (.of (ULift.{u} ℤ)))} :
    Set (Spec (.of (ULift.{u} ℤ)))) from
    dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec _)))
  exact Set.singleton_subset_iff.mpr ⟨y, he⟩

variable [IsIntegral X]

omit [LocallyOfFiniteType p] in
theorem Scheme.Hom.arithmetic_generic_nonclosed [IsDominant p] :
    ¬ IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ)))) := by
  rw [genericPoint_eq_of_isDominant p]
  exact not_isClosed_generic_integer

theorem Scheme.Hom.arithmetic_dimension_pos [Flat p] : 0 < topologicalKrullDim X := by
  have := p.arithmetic_dominant
  exact arithmetic_dimension_pos_of_nonclosed p _ p.arithmetic_generic_nonclosed

omit [LocallyOfFiniteType p] in
/-- The generic residue field of a dominant integral arithmetic
scheme has characteristic zero. -/
theorem Scheme.Hom.arithmetic_generic_charZero [IsDominant p] :
    CharZero (X.residueField (genericPoint X)) := by
  let x := genericPoint X
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ p)
  apply charZero_of_nonclosed_integer_image φ (IsLocalRing.closedPoint _)
  rw [hφ]
  change ¬IsClosed ({p (X.fromSpecResidueField x (IsLocalRing.closedPoint _))} :
    Set (Spec (.of (ULift.{u} ℤ))))
  have ha : X.fromSpecResidueField x (IsLocalRing.closedPoint (X.residueField x)) = x :=
    X.fromSpecResidueField_apply x _
  rw [ha]
  exact p.arithmetic_generic_nonclosed

end AlgebraicGeometry
