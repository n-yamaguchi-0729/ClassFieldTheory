/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianReciprocity

/-! # From local relations to the two maps to a limit of cycle quotients -/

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

namespace CycleFamily

variable {p S} (q : CycleFamily p S) [∀ i, DiscreteTopology (S.X i)]

/-- The simultaneous class of a single zero cycle. -/
def classOf : ZeroCycle X →+ S.inverseLimit where
  toFun := S.inverseLimitLift _ q.compatible
  map_zero' := S.ext fun i => map_zero (q.map i)
  map_add' x y := S.ext fun i => map_add (q.map i) x y

omit [∀ i, DiscreteTopology (S.X i)] in
@[simp]
theorem projection_classOf (i : J) (a : ZeroCycle X) :
    S.projection i (q.classOf a) = q.map i a := rfl

/-- The map from Wiesend classes at a single level, determined by cycles. -/
def wiesendStage (i : J) : Classes p →ₜ+ S.X i :=
  ((respectsCurveRelations_iff_wiesend p _).mp (q.respects i)).choose

omit [IsAddGroupSystem S] in
@[simp]
theorem wiesendStage_cycles (i : J) (a : ZeroCycle X) :
    q.wiesendStage i (cycles p a) = q.map i a :=
  ((respectsCurveRelations_iff_wiesend p _).mp (q.respects i)).choose_spec.1 a

omit [IsAddGroupSystem S] in
theorem compatible_wiesendStage : S.CompatibleMaps (fun i => q.wiesendStage i) := by
  intro i j hij
  refine (cycles_dense p).equalizer
    ((S.continuous_map hij).comp (q.wiesendStage j).continuous)
    (q.wiesendStage i).continuous ?_
  funext a
  simp only [Function.comp_apply, wiesendStage_cycles]
  exact congrFun (q.compatible i j hij) a

/-- The map on Wiesend classes. -/
def fromWiesend : Classes p →ₜ+ S.inverseLimit :=
  S.addGroupLift _ q.compatible_wiesendStage

/-- The map defined on the henselian terms. -/
def fromHenselian : HenselianClasses p →ₜ+ S.inverseLimit :=
  q.fromWiesend.comp ⟨henselianInclusion p, continuous_henselianInclusion p⟩

@[simp]
theorem fromWiesend_cycles (a : ZeroCycle X) : q.fromWiesend (cycles p a) = q.classOf a :=
  S.ext fun i => q.wiesendStage_cycles i a

@[simp]
theorem fromHenselian_cycles (a : ZeroCycle X) :
    q.fromHenselian (henselianCycles p a) = q.classOf a := by
  change q.fromWiesend (henselianInclusion p _) = _
  rw [henselianInclusion_cycles, fromWiesend_cycles]

omit [∀ i, DiscreteTopology (S.X i)] in
theorem dense_classOf [Nonempty J] [IsDirectedOrder J]
    (hs : ∀ i, Function.Surjective (q.map i)) : DenseRange q.classOf :=
  S.denseRange_lift _ q.compatible hs directed_id

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsIntegral X]
    {z : Spec (.of Ω) ⟶ X} (h : ArithmeticSequence p z)

@[simp]
theorem fromGalois_artin (a : ZeroCycle X) : q.fromGalois h (artin p z a) = q.classOf a :=
  S.ext fun i => q.projection_fromGalois_artin h i a

theorem fromGalois_reciprocity (a : Classes p) :
    q.fromGalois h (reciprocity p z a) = q.fromWiesend a := by
  have : T2Space S.inverseLimit := S.t2Space_inverseLimit
  have he : q.fromGalois h ∘ reciprocity p z = q.fromWiesend := by
    refine (cycles_dense p).equalizer
      ((q.fromGalois h).continuous.comp (continuous_reciprocity p z))
      q.fromWiesend.continuous ?_
    funext b
    simp only [Function.comp_apply, reciprocity_cycles, fromGalois_artin, fromWiesend_cycles]
  exact congrFun he a

theorem fromGalois_henselianReciprocity (a : HenselianClasses p) :
    q.fromGalois h (henselianReciprocity p z a) = q.fromHenselian a :=
  q.fromGalois_reciprocity h (henselianInclusion p a)

end CycleFamily

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
