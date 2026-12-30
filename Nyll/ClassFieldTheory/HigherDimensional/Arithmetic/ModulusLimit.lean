/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitReduction

/-! # Arithmetic reciprocity as a limit of ray class groups

For a totally complex number field the abelianized étale fundamental
group of an open arithmetic curve is topologically isomorphic to the
inverse limit over nonzero ideals supported on its boundary. The formulas
below specify both directions on idèles and closed-point Frobenius elements.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicGeometry.FiniteEtale
open ProCGroups.InverseSystems

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "B" => BoundaryIdeal K U

variable [NumberField.IsTotallyComplex K]

/-- Reciprocity in the divisor presentation at every finite modulus. -/
def modulusLimitEquiv : Π ≃ₜ* (modulusSystem K U).inverseLimit :=
  (modulusSystem K U).equivOfSeparating
    (fun i => fundamentalModulusReduction K j z (OrderDual.ofDual i))
    (compatible_fundamentalModulusReduction K j z)
    (fun i => surjective_fundamentalModulusReduction K j z (OrderDual.ofDual i))
    (fun g hg => fundamentalModulusReduction_separates K j z g
      (fun I => hg (OrderDual.toDual I)))

theorem modulusLimitEquiv_apply (g : Π) :
    modulusLimitEquiv K j z g = fundamentalModulusLimit K j z g := rfl

@[simp]
theorem projection_modulusLimitEquiv (I : B) (g : Π) :
    (modulusSystem K U).projection (OrderDual.toDual I) (modulusLimitEquiv K j z g) =
      fundamentalModulusReduction K j z I g := rfl

@[simp]
theorem modulusLimitEquiv_curveReciprocity (a : C) :
    modulusLimitEquiv K j z (ρ a) = modulusLimitReduction K U a :=
  fundamentalModulusLimit_curveReciprocity K j z a

@[simp]
theorem modulusLimitEquiv_symm_reduction (a : C) :
    (modulusLimitEquiv K j z).symm (modulusLimitReduction K U a) = ρ a :=
  (modulusLimitEquiv K j z).symm_apply_eq.mpr
    (modulusLimitEquiv_curveReciprocity K j z a).symm

@[simp]
theorem modulusLimitEquiv_symm_henselian (a : henselianClasses K U) :
    (modulusLimitEquiv K j z).symm (henselianModulusLimitReduction K U a) = ρ a.val :=
  modulusLimitEquiv_symm_reduction K j z a.val

theorem modulusLimitEquiv_symm_point (x : closedPoints X) :
    let := finite_residueField K j x
    (modulusLimitEquiv K j z).symm (modulusLimitReduction K U
      (cycles K j (ZeroCycle.point x)).toMul) = closedPointFrobenius z x := by
  intro fin
  rw [modulusLimitEquiv_symm_reduction, curveReciprocity_point]

/-- The same limit in classical ray class coordinates. -/
def rayLimitEquiv : Π ≃ₜ* (raySystem K U).inverseLimit :=
  (modulusLimitEquiv K j z).trans (modulusRayLimitEquiv K U)

@[simp]
theorem projection_rayLimitEquiv (I : B) (g : Π) :
    (raySystem K U).projection (OrderDual.toDual I) (rayLimitEquiv K j z g) =
      modulusRayEquiv K I.val (fundamentalModulusReduction K j z I g) :=
  projection_modulusRayLimitEquiv K U I (modulusLimitEquiv K j z g)

theorem projection_rayLimitEquiv_idele (I : B) (a : IdeleGroup K) :
    (raySystem K U).projection (OrderDual.toDual I)
      (rayLimitEquiv K j z (ρ (fromIdele K U a))) =
        QuotientGroup.mk (IdeleGroup.toStandardClass K a) := by
  rw [projection_rayLimitEquiv, fundamentalModulusReduction_curveReciprocity,
    modulusReduction_idele, modulusRayEquiv_mk]
  rfl

/-- A closed prime acts by the class of its uniformizer, with the arithmetic
Frobenius convention at every level. -/
theorem projection_rayLimitEquiv_frobenius (I : B) (v : U) :
    let := finite_residueField K j (primePoint K j v)
    (raySystem K U).projection (OrderDual.toDual I)
      (rayLimitEquiv K j z (closedPointFrobenius z (primePoint K j v))) =
        QuotientGroup.mk (IdeleGroup.toStandardClass K (IdeleGroup.finitePrimeIdele v.val)) := by
  intro fin
  rw [← curveReciprocity_point K j z (primePoint K j v), cycles_prime]
  exact projection_rayLimitEquiv_idele K j z I _

/-- A compatible family represented by a single idèle is sent back to
its arithmetic Artin element. -/
theorem rayLimitEquiv_symm_idele (r : (raySystem K U).inverseLimit) (a : IdeleGroup K)
    (h : ∀ I : B, (raySystem K U).projection (OrderDual.toDual I) r =
      QuotientGroup.mk (IdeleGroup.toStandardClass K a)) :
    (rayLimitEquiv K j z).symm r = ρ (fromIdele K U a) := by
  apply (rayLimitEquiv K j z).symm_apply_eq.mpr
  apply (raySystem K U).ext
  intro i
  exact (h (OrderDual.ofDual i)).trans
    (projection_rayLimitEquiv_idele K j z (OrderDual.ofDual i) a).symm

@[simp]
theorem rayLimitEquiv_symm_divisor (r : (modulusSystem K U).inverseLimit) :
    (rayLimitEquiv K j z).symm (modulusRayLimitEquiv K U r) = (modulusLimitEquiv K j z).symm r :=
  congrArg (modulusLimitEquiv K j z).symm ((modulusRayLimitEquiv K U).symm_apply_apply r)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
