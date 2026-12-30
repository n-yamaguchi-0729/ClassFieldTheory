/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue
public import Nyll.SchemeTheory.Morphisms.CountableFiniteType
import Nyll.GaloisCohomology.FieldTheory.FiniteTypeClosedResidue

/-! # Closed points for schemes locally of finite type over the integers -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

theorem isNoetherianRing_uliftInt : IsNoetherianRing (ULift.{u} ℤ) :=
  isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv (R := ℤ)).symm

theorem jacobsonSpace_spec_uliftInt : JacobsonSpace (Spec (.of (ULift.{u} ℤ))) :=
  PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp
    ((isJacobsonRing_iso ULift.ringEquiv).mpr FieldTheory.int_isJacobsonRing)

include p

theorem Scheme.Hom.arithmetic_jacobson : JacobsonSpace X := by
  have := jacobsonSpace_spec_uliftInt.{u}
  exact LocallyOfFiniteType.jacobsonSpace p

theorem Scheme.Hom.arithmetic_locallyNoetherian : IsLocallyNoetherian X := by
  have := isNoetherianRing_uliftInt.{u}
  exact LocallyOfFiniteType.isLocallyNoetherian p

theorem Scheme.Hom.arithmetic_noetherian [QuasiCompact p] : IsNoetherian X :=
  have := p.arithmetic_locallyNoetherian
  have := QuasiCompact.compactSpace_of_compactSpace p
  ⟨⟩

/-- The residue field of every closed point is a finite field, also
in mixed characteristic and in an arbitrary scheme universe. -/
theorem Scheme.Hom.arithmetic_finite_residueField (x : closedPoints X) :
    Finite (X.residueField x.val) := by
  have : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  have h : LocallyOfFiniteType (X.fromSpecResidueField x.val ≫ p) := inferInstance
  obtain ⟨φ, he : Spec.map φ = _⟩ :=
    Spec.homEquiv.symm.surjective (X.fromSpecResidueField x.val ≫ p)
  rw [← he] at h
  have hφ : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp h
  have hz : RingHom.FiniteType (algebraMap ℤ (ULift.{u} ℤ)) :=
    RingHom.FiniteType.of_surjective _ (fun y ↦ ⟨y.down, by
        ext
        simp only [algebraMap_int_eq, eq_intCast, ULift.down_intCast, Int.cast_eq]⟩)
  have hc := hφ.comp hz
  rw [show φ.hom.comp (algebraMap ℤ (ULift.{u} ℤ)) =
    algebraMap ℤ (X.residueField x.val) from Subsingleton.elim _ _] at hc
  have : Algebra.FiniteType ℤ (X.residueField x.val) := RingHom.finiteType_algebraMap.mp hc
  exact FieldTheory.finite_of_finiteType_int _

end AlgebraicGeometry
