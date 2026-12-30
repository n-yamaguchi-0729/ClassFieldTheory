/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianIdeles
public import Nyll.ProCGroups.Topologies.RestrictedQuotient
public import Nyll.ProCGroups.Topologies.QuotientComparison

/-! # The quotient topology of the henselian open-curve group -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {I : Type*}
    (v : I → Place k K)

open Topology ProCGroups

variable [HasPrincipalDivisors k K]

/-- The diagonal and interior relations, now inside the henselian idèles. -/
def henselianRelations : Subgroup (henselianIdeles v) :=
  (interiorUnits v ⊔ IdeleGroup.principalSubgroup k K).comap (henselianIdeles v).subtype

/-- Map the henselian idèles to their classes in the full group. -/
def henselianProjection : henselianIdeles v →* henselianOpenCurveClasses v :=
  restrictToImage (openCurveIdele v).toMonoidHom (henselianIdeles v)

theorem henselianProjection_val (a : henselianIdeles v) :
    (henselianProjection v a).val = openCurveIdele v a.val := rfl

theorem henselianProjection_ker : (henselianProjection v).ker = henselianRelations v := by
  rw [henselianRelations, ← openCurveIdele_ker]
  ext a
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem isOpenMap_henselianProjection : IsOpenMap (henselianProjection v) :=
  isOpenMap_restrictToImage _ _ (isOpenMap_openCurveIdele v) (openCurveIdele_ker_le v)

theorem isQuotientMap_henselianProjection : IsQuotientMap (henselianProjection v) :=
  isQuotientMap_restrictToImage _ _ (openCurveIdele v).continuous
    (isOpenMap_openCurveIdele v) (openCurveIdele_ker_le v)

/-- The topology induced from the complete presentation agrees with the
quotient topology of the henselian presentation, without taking closures. -/
def henselianIdeleEquiv :
    (henselianIdeles v ⧸ henselianRelations v) ≃ₜ* henselianOpenCurveClasses v :=
  quotientComparison (QuotientGroup.mk' _) (henselianProjection v)
    (QuotientGroup.isQuotientMap_mk _) (isQuotientMap_henselianProjection v)
    ((QuotientGroup.ker_mk' _).trans (henselianProjection_ker v).symm)

theorem henselianIdeleEquiv_mk (a : henselianIdeles v) :
    henselianIdeleEquiv v (QuotientGroup.mk a) = henselianProjection v a :=
  quotientComparison_apply _ _ _ _ _ a

end FunctionField.RayClass
