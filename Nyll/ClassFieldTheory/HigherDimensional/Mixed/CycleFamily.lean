/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCharacters
public import Nyll.ProCGroups.InverseSystems.AdditiveQuotientLimits
public import Nyll.ProCGroups.InverseSystems.CofinalityAndDensity

/-! # The inverse comparison map from Frobenius cycles

Compatible maps on cycles which respect the local relations induce a single
continuous map from the abelianized fundamental group. If cycles generate every
stage, this map is surjective and every stage is finite. -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

open AlgebraicGeometry.FiniteEtale ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {J : Type v} [Preorder J] (S : InverseSystem.{v, w} (I := J))
    [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]

/-- A compatible system of cycle maps with separate congruence conditions
on the normalizations of curves. -/
structure CycleFamily where
  /-- Cycle maps at each stage. -/
  map : ∀ i, ZeroCycle X →+ S.X i
  /-- Changing the index preserves the class of every cycle. -/
  compatible : S.CompatibleMaps (fun i => map i)
  /-- Each curve map extends across its local terms. -/
  respects : ∀ i, RespectsCurveRelations p (map i)

namespace CycleFamily

variable {p S} (q : CycleFamily p S) [∀ i, DiscreteTopology (S.X i)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsIntegral X]
    {z : Spec (.of Ω) ⟶ X} (h : ArithmeticSequence p z)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive Π
local notation "ρ" => reciprocity p z

omit [IsAddGroupSystem S] in
theorem compatible_ofCycles (h : ArithmeticSequence p z) :
    S.CompatibleMaps (fun i => h.ofCycles (q.map i) (q.respects i)) := by
  intro i j hij
  refine h.dense_artin.equalizer ((S.continuous_map hij).comp
    (h.ofCycles (q.map j) (q.respects j)).continuous) (h.ofCycles _ _).continuous ?_
  funext a
  simp only [Function.comp_apply, ArithmeticSequence.ofCycles_artin]
  exact congrFun (q.compatible i j hij) a

/-- The map from the abelianized fundamental group to the projective limit. -/
def fromGalois (h : ArithmeticSequence p z) : B →ₜ+ S.inverseLimit :=
  S.addGroupLift _ (q.compatible_ofCycles h)

@[simp]
theorem projection_fromGalois (i : J) (a : B) :
    S.projection i (q.fromGalois h a) = h.ofCycles (q.map i) (q.respects i) a := rfl

@[simp]
theorem projection_fromGalois_artin (i : J) (a : ZeroCycle X) :
    S.projection i (q.fromGalois h (artin p z a)) = q.map i a :=
  h.ofCycles_artin (q.map i) (q.respects i) a

variable (hs : ∀ i, Function.Surjective (q.map i))

omit [IsAddGroupSystem S] in
include h hs in
theorem finite_stage (i : J) : Finite (S.X i) :=
  h.finite_ofCycles (q.map i) (q.respects i) (hs i)

variable [Nonempty J] [IsDirectedOrder J]

include hs in
theorem surjective_fromGalois : Function.Surjective (q.fromGalois h) := by
  have : CompactSpace B := inferInstanceAs (CompactSpace Π)
  exact S.surjective_addGroupLift _ (q.compatible_ofCycles h)
    fun i => h.surjective_ofCycles (q.map i) (q.respects i) (hs i)

end CycleFamily

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
