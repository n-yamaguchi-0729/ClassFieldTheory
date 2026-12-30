/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveModel
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerOpen

/-! # The image of a normalized arithmetic curve on the integer base -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {T Y : Scheme.{u}} [IsIntegral T] [IsIntegral Y]

/-- The canonical map from the vertical ground field to the base. -/
def primeMap (v : closedPoints (Spec (.of (ULift.{u} ℤ)))) :
    Spec (.of (PrimeField v)) ⟶ Spec (.of (ULift.{u} ℤ)) :=
  (Spec (.of (ULift.{u} ℤ))).fromSpecResidueField v.val

instance (v : closedPoints (Spec (.of (ULift.{u} ℤ)))) :
    IsClosedImmersion (primeMap v) :=
  isClosed_singleton_iff_isClosedImmersion.mp v.property

omit [IsIntegral T] in
theorem vertical_base (v : closedPoints (Spec (.of (ULift.{u} ℤ))))
    (c : T ⟶ Spec (.of (PrimeField v))) (x : T) :
    specULiftZIsTerminal.from T x = v.val := by
  rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from T) (c ≫ primeMap v),
    Scheme.Hom.comp_apply]
  have he : Set.range (primeMap v) = {v.val} := Scheme.range_fromSpecResidueField _
  exact show primeMap v (c x) ∈ {v.val} by rw [← he]; exact Set.mem_range_self _

theorem horizontal_base (K : Type u) [Field K] [NumberField K]
    (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j] :
    ¬ IsClosed ({specULiftZIsTerminal.from T (genericPoint T)} :
      Set (Spec (.of (ULift.{u} ℤ)))) := by
  intro hc
  obtain ⟨k, h, hf, c, _⟩ := Scheme.Hom.exists_vertical_structure
    (specULiftZIsTerminal.from T) hc
  obtain ⟨φ, _⟩ := Spec.homEquiv.symm.surjective (Arithmetic.genericSource K j ≫ c)
  have : CharZero k :=
    (φ.hom : k →+* K).charZero
  exact not_finite k

theorem generic_base_eq (f : T ⟶ Y) [IsDominant f] :
    specULiftZIsTerminal.from T (genericPoint T) =
      specULiftZIsTerminal.from Y (genericPoint Y) := by
  rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from T)
    (f ≫ specULiftZIsTerminal.from Y), Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant]

omit [IsIntegral Y] in
theorem vertical_base_unique (v w : closedPoints (Spec (.of (ULift.{u} ℤ))))
    (c : T ⟶ Spec (.of (PrimeField v))) (d : Y ⟶ Spec (.of (PrimeField w)))
    (f : T ⟶ Y) : v = w := by
  apply Subtype.ext
  exact (vertical_base v c (genericPoint T)).symm.trans (vertical_base w (f ≫ d) _)

omit [IsIntegral T] [IsIntegral Y] in
theorem vertical_commutes (v : closedPoints (Spec (.of (ULift.{u} ℤ))))
    (c : T ⟶ Spec (.of (PrimeField v))) (d : Y ⟶ Spec (.of (PrimeField v)))
    (f : T ⟶ Y) : f ≫ d = c :=
  (cancel_mono (primeMap v)).mp (specULiftZIsTerminal.hom_ext _ _)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
