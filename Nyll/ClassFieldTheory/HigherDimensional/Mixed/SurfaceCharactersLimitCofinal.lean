/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleExtension
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleSeparation
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianPush
public import Nyll.ProCGroups.InverseSystems.AdditiveKernelComparison

/-! # Finite pushforward between cofinal cycle presentations

Cofinality is only needed for the source. Pull the open kernel of a
target stage back to the Wiesend group and choose a source stage
detecting it on cycles. This argument works independently of a choice
of finite extension of the map to compactifications. -/

@[expose] public section

noncomputable section

universe u v w s t

open CategoryTheory TopologicalSpace AlgebraicGeometry
open ProCGroups.Abelian ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

attribute [local instance] instAddCommGroupAddInverseLimit
attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

namespace CycleFamily

variable {X Y : Scheme.{u}} [JacobsonSpace X]
    {p : X ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {r : Y ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType r] [QuasiCompact r] [IsSeparated r]
    {I : Type v} [Preorder I] {J : Type w} [Preorder J]
    {S : InverseSystem.{v, s} (I := I)} [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
    {T : InverseSystem.{w, t} (I := J)} [∀ j, AddCommGroup (T.X j)] [IsAddGroupSystem T]
    [∀ i, DiscreteTopology (S.X i)] [∀ j, DiscreteTopology (T.X j)]
    (A : CycleFamily p S) (B : CycleFamily r T) (g : Y ⟶ X) [IsFinite g]
    (hc : B.Cofinal) (hs : ∀ j, Function.Surjective (B.map j))

include hc in
omit [∀ j, DiscreteTopology (T.X j)] [IsAddGroupSystem S] [IsAddGroupSystem T] in
theorem exists_push_stage (i : I) :
    ∃ j, (B.map j).ker ≤ ((A.map i).comp (ZeroCycle.push g)).ker := by
  let φ : Classes r →ₜ+ S.X i :=
    (A.wiesendStage i).comp ⟨push r p g, continuous_push r p g⟩
  let H : OpenAddSubgroup (Classes r) :=
    ⟨φ.toAddMonoidHom.ker, (isOpen_discrete ({0} : Set (S.X i))).preimage φ.continuous⟩
  obtain ⟨j, hj⟩ := hc H
  refine ⟨j, fun a ha => ?_⟩
  have he : A.wiesendStage i (push r p g (cycles r a)) = 0 := hj ha
  rw [push_cycles, wiesendStage_cycles] at he
  exact he

variable [Nonempty J] [IsDirectedOrder J]

include hc hs in
theorem existsUnique_pushOfCofinal :
    ∃! L : T.inverseLimit →ₜ+ S.inverseLimit,
      ∀ a, L (B.classOf a) = A.classOf (ZeroCycle.push g a) := by
  apply (T.existsUnique_add_extension_iff B.classOf hs S
    (A.classOf.comp (ZeroCycle.push g))).mpr
  exact A.exists_push_stage B g hc

/-- Pushforward determined by the maps on cycles. -/
def pushOfCofinal : T.inverseLimit →ₜ+ S.inverseLimit :=
  (A.existsUnique_pushOfCofinal B g hc hs).choose

theorem pushOfCofinal_classOf (a : ZeroCycle Y) :
    A.pushOfCofinal B g hc hs (B.classOf a) = A.classOf (ZeroCycle.push g a) :=
  (A.existsUnique_pushOfCofinal B g hc hs).choose_spec.1 a

theorem pushOfCofinal_unique (L : T.inverseLimit →ₜ+ S.inverseLimit)
    (hL : ∀ a, L (B.classOf a) = A.classOf (ZeroCycle.push g a)) :
    L = A.pushOfCofinal B g hc hs :=
  (A.existsUnique_pushOfCofinal B g hc hs).choose_spec.2 L hL

theorem pushOfCofinal_fromWiesend (a : Classes r) :
    A.pushOfCofinal B g hc hs (B.fromWiesend a) = A.fromWiesend (push r p g a) := by
  have : T2Space S.inverseLimit := S.t2Space_inverseLimit
  have h : A.pushOfCofinal B g hc hs ∘ B.fromWiesend = A.fromWiesend ∘ push r p g := by
    refine (cycles_dense r).equalizer
      ((A.pushOfCofinal B g hc hs).continuous.comp B.fromWiesend.continuous)
      (A.fromWiesend.continuous.comp (continuous_push r p g)) ?_
    funext b
    simp only [Function.comp_apply, fromWiesend_cycles, push_cycles, pushOfCofinal_classOf]
  exact congrFun h a

theorem pushOfCofinal_fromHenselian (a : HenselianClasses r) :
    A.pushOfCofinal B g hc hs (B.fromHenselian a) = A.fromHenselian (henselianPush r p g a) := by
  change A.pushOfCofinal B g hc hs (B.fromWiesend (henselianInclusion r a)) =
    A.fromWiesend (henselianInclusion p _)
  rw [pushOfCofinal_fromWiesend, henselianInclusion_push]

theorem projection_pushOfCofinal (i : I) (j : J) (φ : T.X j →+ S.X i)
    (hφ : ∀ a, φ (B.map j a) = A.map i (ZeroCycle.push g a)) (x : T.inverseLimit) :
    S.projection i (A.pushOfCofinal B g hc hs x) = φ (T.projection j x) := by
  have h : S.projection i ∘ A.pushOfCofinal B g hc hs = φ ∘ T.projection j := by
    refine (B.dense_classOf hs).equalizer
      ((S.continuous_projection i).comp (A.pushOfCofinal B g hc hs).continuous)
      ((show Continuous φ from continuous_of_discreteTopology).comp (T.continuous_projection j)) ?_
    funext a
    simp only [Function.comp_apply, projection_classOf, pushOfCofinal_classOf, hφ]
  exact congrFun h x

end CycleFamily

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
