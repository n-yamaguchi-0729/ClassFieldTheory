/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomology
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCongruence

/-! # The congruence kernel on each normalized curve

The same description works on a horizontal curve with real places. No
positivity condition is present in the modulus of the relative sheaf.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses ProCGroups.InverseSystems.instAddCommGroupAddInverseLimit

variable {X T : Scheme.{u}} {U : X.Opens} [IsIntegral T]
    {f : T ⟶ U.toScheme} {m : CurveModel T}
    (r : CurveRestriction f m)

theorem cycleMap_ker (I : Modulus U) :
    (r.cycleMap I).ker = m.relations (r.condition I) := by
  ext x
  rw [AddMonoidHom.mem_ker]
  cases r with
  | vertical v d j g _ hg =>
    let J := curveModulus U j.opensRange g hg I
    change projection j.opensRange 1 J (Curve.cycle d j x) = 0 ↔
      curveCycles (j ≫ d) x ∈ curveRayUnits (j ≫ d) (curvePlaceModulus d j J)
    rw [Curve.projection_cycle]
    exact Curve.stage_eq_zero_iff d j J _
  | horizontal K j g _ hg =>
    let J := curveModulus U j.opensRange g hg I
    let e := boundaryIdealOrderIso K j.opensRange (Set.range_nonempty j)
    have aux : ∀ A : Modulus j.opensRange, horizontalCycle K j A x = 0 ↔
        Arithmetic.cycles K j x ∈ integerRayCondition K j.opensRange (e.symm A) := by
      intro A
      obtain ⟨a, rfl⟩ := e.surjective A
      rw [OrderIso.symm_apply_apply]
      change projection j.opensRange 1 (e a) (integerClass K j (Arithmetic.cycles K j x)) = 0 ↔ _
      dsimp only [e]
      rw [projection_integerClass K j a]
      exact (arithmeticEquiv K a.val a.property.1).map_eq_zero_iff
    exact aux J

/-- Congruence classes on a normalized curve, computed by the first
relative Nisnevich group of its proper completion. -/
def cycleMapEquiv (I : Modulus U) :
    (ZeroCycle T ⧸ m.relations (r.condition I)) ≃+
      KatoSaito.Classes (r.inducedModulus I).val 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (r.cycleMap_ker I).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (r.cycleMap I) (r.cycleMap_surjective I))

@[simp]
theorem cycleMapEquiv_mk (I : Modulus U) (x : ZeroCycle T) :
    r.cycleMapEquiv I (QuotientAddGroup.mk x) = r.cycleMap I x := rfl

theorem cycleMapEquiv_symm_cycleMap (I : Modulus U) (x : ZeroCycle T) :
    (r.cycleMapEquiv I).symm (r.cycleMap I x) = QuotientAddGroup.mk x :=
  (r.cycleMapEquiv I).symm_apply_apply (QuotientAddGroup.mk x)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
