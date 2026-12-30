/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticClosedPoint
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
public import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Regular loci and affine coordinate rings over the integers -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

theorem locallyOfFiniteType_integer_spec_iff {R : Type u} [CommRing R]
    (p : Spec (.of R) ⟶ Spec (.of (ULift.{u} ℤ))) :
    LocallyOfFiniteType p ↔ Algebra.FiniteType ℤ R := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective p
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), ← RingHom.finiteType_algebraMap]
  have hz : RingHom.FiniteType (algebraMap ℤ (ULift.{u} ℤ)) :=
    RingHom.FiniteType.of_surjective _ (fun y ↦ ⟨y.down, by
        ext
        simp only [algebraMap_int_eq, eq_intCast, ULift.down_intCast, Int.cast_eq]⟩)
  rw [show algebraMap ℤ R = φ.hom.comp (algebraMap ℤ (ULift.{u} ℤ)) from Subsingleton.elim _ _]
  exact ⟨fun h ↦ h.comp hz, fun h ↦ RingHom.FiniteType.of_comp_finiteType h⟩

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

include p

theorem Scheme.Hom.arithmetic_regularLocus : IsOpen (regularLocus X) := by
  have := p.arithmetic_locallyNoetherian
  have : CharZero (ULift.{u} ℤ) :=
    charZero_of_injective_ringHom (f := (ULift.ringEquiv (R := ℤ)).symm.toRingHom)
      (ULift.ringEquiv (R := ℤ)).symm.injective
  have : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    IsPrincipalIdealRing.of_surjective (algebraMap ℤ (ULift.{u} ℤ)) (fun y ↦ ⟨y.down, rfl⟩)
  exact (Scheme.isJ2_of_locallyOfFiniteType_over_dedekindDomain (ULift.{u} ℤ) p).isOpen_regularLocus
    (𝟙 X)

/-- A closed-point criterion for regularity, also for non-flat schemes. -/
theorem Scheme.Hom.arithmetic_regular_iff :
    IsRegular X ↔ ∀ x : closedPoints X, IsRegularLocalRing (X.presheaf.stalk x.val) := by
  rw [isRegular_iff_regular_stalks]
  refine ⟨fun h x ↦ h.2 x.val, fun h ↦ ⟨p.arithmetic_locallyNoetherian, fun x ↦ ?_⟩⟩
  have := p.arithmetic_jacobson
  by_contra hn
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints (Z := (regularLocus X)ᶜ)
    ⟨x, hn⟩ p.arithmetic_regularLocus.isClosed_compl.isLocallyClosed
  exact hy (h ⟨y, hc⟩)

end AlgebraicGeometry
