/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Nyll.SchemeTheory.Compat.KernelExact
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyKernel
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticInterior
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveInterior
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCurveQuotient

/-! # A common interior presentation for horizontal and vertical curves -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses ProCGroups.InverseSystems.instAddCommGroupAddInverseLimit

variable {X T : Scheme.{u}} {U : X.Opens}
    {f : T ⟶ U.toScheme} {m : CurveModel T}
    (r : CurveRestriction f m)

instance completion_isIntegral : IsIntegral r.completion := by
  cases r with
  | @vertical _ D _ _ _ _ _ _ _ _ _ _ _ => exact inferInstanceAs (IsIntegral D)
  | horizontal K _ _ _ _ => exact inferInstanceAs (IsIntegral (Spec (.of (𝓞 K))))

instance completion_jacobson : JacobsonSpace r.completion := by
  cases r with
  | @vertical _ D _ d sm pr _ _ _ _ _ _ _ =>
    nyll_kernel_exact LocallyOfFiniteType.jacobsonSpace d
  | horizontal K _ _ _ _ => exact Arithmetic.jacobson_spec_integers K

instance completion_isNoetherian : IsNoetherian r.completion := by
  cases r with
  | @vertical _ D _ d sm pr _ _ _ _ _ _ _ =>
    nyll_kernel_exact LocallyOfFiniteType.isNoetherian d
  | horizontal K _ _ _ _ => exact inferInstanceAs (IsNoetherian (Spec (.of (𝓞 K))))

instance completion_isNormal : IsNormal r.completion := by
  cases r with
  | @vertical _ D _ d sm pr _ _ _ _ _ _ _ =>
    nyll_kernel_exact isNormal_of_isRegular _ (isRegular_of_smooth_over_field d)
  | horizontal K _ _ _ _ => exact IsNormalIntegral.isNormal (Spec (.of (𝓞 K)))

theorem completion_height : Order.height (genericPoint r.completion) = 1 := by
  cases r with
  | @vertical _ D _ d sm pr _ _ _ _ _ _ _ =>
    nyll_kernel_exact Curve.curve_height d
  | horizontal K _ _ _ _ => exact integer_height K

open Scheme.Nisnevich.MilnorSupport

attribute [local instance] open_cycle_jacobson

variable [IsIntegral T]

local notation "W" => Scheme.Hom.opensRange r.embedding
local notation "g₀" => Scheme.Hom.isoOpensRange r.embedding

omit [IsIntegral T] in
private theorem projection_comp_interior {Y : Scheme.{u}} [JacobsonSpace Y]
    {V : Y.Opens} {n : ℕ} (e : ∀ x : closedPoints V.toScheme, InteriorPointH x n ≃+ ℤ)
    (I : Modulus V) (b : ZeroCycle T →+ classGroup V n)
    (g : ZeroCycle T →+ ZeroCycle V.toScheme) (h : b = (interiorCycleLimit e).comp g) :
    (projection V n I).comp b = (interiorCycle e I).comp g := by
  rw [h]
  exact DFunLike.ext _ _ fun a => projection_interiorCycleLimit e I (g a)

/-- The idèlic definition on each curve agrees with the class
of the cycle obtained from the local coniveau generators. -/
theorem cycleMap_eq_interior (I : Modulus U) :
    r.cycleMap I = (interiorCycle (curvePointDegree r.completion_height)
      (r.inducedModulus I)).comp (ZeroCycle.push (g₀).hom) := by
  cases r with
  | @vertical _ D _ d sm pr j _ _ _ g _ hg =>
    let A := curveModulus U j.opensRange g hg I
    have hj := LocallyOfFiniteType.jacobsonSpace d
    have hn := LocallyOfFiniteType.isNoetherian d
    have hr := isNormal_of_isRegular _ (isRegular_of_smooth_over_field d)
    have e := Curve.cycle_eq_interiorCycleLimit d j
    nyll_kernel_exact projection_comp_interior _ A _ _ e
  | horizontal K j g _ hg =>
    let A := curveModulus U j.opensRange g hg I
    have hj := Arithmetic.jacobson_spec_integers K
    have hr := IsNormalIntegral.isNormal (Spec (.of (𝓞 K)))
    have e := integerClass_cycles_eq K j
    nyll_kernel_exact projection_comp_interior _ A _ _ e

theorem cycleMap_ker_eq_openPrincipal (I : Modulus U) :
    (r.cycleMap I).ker =
      (openPrincipalRelations W (r.inducedModulus I).val).comap (ZeroCycle.push (g₀).hom) := by
  have hu : genericPoint r.completion ∈ W :=
    (genericPoint_specializes _).mem_open (W).isOpen
      (Set.mem_range_self (Classical.arbitrary T))
  rw [cycleMap_eq_interior, ← AddMonoidHom.comap_ker, curveInteriorCycle_ker _ hu]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
