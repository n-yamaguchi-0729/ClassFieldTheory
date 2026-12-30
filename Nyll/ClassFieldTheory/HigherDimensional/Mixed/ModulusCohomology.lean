/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusCycles

/-! # A common modulus computed from the first cohomology of all curves

The ambient scheme can have any dimension. A map out of its zero cycles
descends to the common-modulus quotient precisely when its restriction
to every normalized closed curve descends to first Nisnevich cohomology
at the pulled-back ideal.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito ProCGroups.Abelian ProCGroups.InverseSystems
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete
attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "r" C:max => CurveRestriction.ofFinite q (ClosedCurve.inclusion C)
  (ClosedCurve.model C)
local notation "Q" => modulusFamily q p
local notation "S" => modulusSystem q p

/-- The common relations are exactly the pushforwards of kernels of
cycle maps on the completed curves with the specified ideal. -/
theorem modulusRelations_eq_curveKernels (I : Modulus U) :
    let := p.arithmetic_jacobson
    modulusRelations q p I =
      ⨆ C : ClosedCurve p, ((r C).cycleMap I).ker.map (ZeroCycle.push C.inclusion) := by
  intro jac
  exact iSup_congr fun C => congrArg (fun L => AddSubgroup.map (ZeroCycle.push C.inclusion) L)
    ((r C).cycleMap_ker I).symm

theorem modulusRelations_le_ker_iff (I : Modulus U) {A : Type*} [AddCommGroup A]
    (a : ZeroCycle U.toScheme →+ A) :
    let := p.arithmetic_jacobson
    modulusRelations q p I ≤ a.ker ↔ ∀ C : ClosedCurve p,
      ∃ b : KatoSaito.Classes ((r C).inducedModulus I).val 1 →+ A,
        b.comp ((r C).cycleMap I) = a.comp (ZeroCycle.push C.inclusion) := by
  intro jac
  rw [modulusRelations_eq_curveKernels, iSup_le_iff]
  apply forall_congr'
  intro C
  let f := (r C).cycleMap I
  let g := a.comp (ZeroCycle.push C.inclusion)
  rw [AddSubgroup.map_le_iff_le_comap]
  change f.ker ≤ g.ker ↔ ∃ b, AddMonoidHom.comp b f = g
  constructor
  · intro h
    exact ⟨f.liftOfSurjective ((r C).cycleMap_surjective I) ⟨g, h⟩,
      f.liftOfRightInverse_comp _ _ _⟩
  rintro ⟨b, hb⟩
  rw [← hb]
  intro x hx
  exact (congrArg b (AddMonoidHom.mem_ker.mp hx)).trans (map_zero _)

/-- Push a cohomology class on the completed normalized curve to the
common-modulus quotient of the ambient scheme. -/
def modulusCurveClass (I : Modulus U) (C : ClosedCurve p) :
    KatoSaito.Classes ((r C).inducedModulus I).val 1 →+ (S).X (OrderDual.toDual I) :=
  let := p.arithmetic_jacobson
  let a := (Q).map (OrderDual.toDual I)
  let h : modulusRelations q p I ≤ a.ker := (modulusFamily_ker q p (OrderDual.toDual I)).ge
  ((modulusRelations_le_ker_iff q p I a).mp h C).choose

theorem modulusCurveClass_cycleMap (I : Modulus U) (C : ClosedCurve p)
    (a : ZeroCycle C.normalized) :
    let := p.arithmetic_jacobson
    modulusCurveClass q p I C ((r C).cycleMap I a) =
      (Q).map (OrderDual.toDual I) (ZeroCycle.push C.inclusion a) := by
  intro jac
  let g := (Q).map (OrderDual.toDual I)
  have h : modulusRelations q p I ≤ g.ker := (modulusFamily_ker q p (OrderDual.toDual I)).ge
  exact DFunLike.congr_fun ((modulusRelations_le_ker_iff q p I g).mp h C).choose_spec a

theorem modulusCurveClass_transition {I J : Modulus U} (e : I ≤ J) (C : ClosedCurve p)
    (a : KatoSaito.Classes ((r C).inducedModulus I).val 1) :
    (S).map (show OrderDual.toDual J ≤ OrderDual.toDual I from e)
      (modulusCurveClass q p I C a) =
    modulusCurveClass q p J C (transition (I := ((r C).inducedModulus I).val)
      (J := ((r C).inducedModulus J).val) ((r C).inducedModulus_mono e) 1 a) := by
  obtain ⟨x, rfl⟩ := (r C).cycleMap_surjective I a
  rw [CurveRestriction.transition_cycleMap _ e, modulusCurveClass_cycleMap,
    modulusCurveClass_cycleMap]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
