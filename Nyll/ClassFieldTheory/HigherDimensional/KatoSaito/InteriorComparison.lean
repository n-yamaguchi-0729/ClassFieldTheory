/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ModulusIndex
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCycle
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusCycles
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleExtension
public import Nyll.ProCGroups.InverseSystems.AdditiveKernelEquivalence

/-! # Comparing the ambient cohomology filtration with curve congruences

Both directions are determined on the same group of zero cycles. No
assumption of equality at a prescribed ideal is needed. The comparison
itself does not use a number field in the constant field.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Mixed

attribute [local instance] instAddCommGroupAddInverseLimit
attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens} [JacobsonSpace X] {d : ℕ}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (e : ∀ x : closedPoints U.toScheme, InteriorPointH x d ≃+ ℤ)

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

local notation "S" => modulusSystem q p
local notation "Q" => modulusFamily q p
local notation "T" => classSystem U d

theorem projection_comp_interiorCycleLimit (I : Modulus U) :
    (projection U d I).comp (interiorCycleLimit e) = interiorCycle e I :=
  DFunLike.ext _ _ (projection_interiorCycleLimit e I)

theorem modulusLift_iff :
    (∃! g : (S).inverseLimit →ₜ+ classGroup U d,
      ∀ a, g ((Q).classOf a) = interiorCycleLimit e a) ↔
    ∀ I, ∃ J, modulusRelations q p J ≤ (interiorCycle e I).ker := by
  refine ((S).existsUnique_add_extension_iff (Q).classOf (modulusFamily_surjective q p)
    T (interiorCycleLimit e)).trans ?_
  refine forall_congr' fun I => exists_congr fun J => ?_
  change ((Q).map J).ker ≤ ((projection U d (OrderDual.ofDual I)).comp
    (interiorCycleLimit e)).ker ↔ _
  rw [modulusFamily_ker, projection_comp_interiorCycleLimit]
  rfl

variable (hs : ∀ I, Function.Surjective (interiorCycle e I))

include hs in
theorem interiorLift_iff :
    (∃! g : classGroup U d →ₜ+ (S).inverseLimit,
      ∀ a, g (interiorCycleLimit e a) = (Q).classOf a) ↔
    ∀ J, ∃ I, (interiorCycle e I).ker ≤ modulusRelations q p J := by
  have h : ∀ i, Function.Surjective ((projectionAddHom T i).comp (interiorCycleLimit e)) := by
    intro i
    change Function.Surjective ((projection U d (OrderDual.ofDual i)).comp (interiorCycleLimit e))
    rw [projection_comp_interiorCycleLimit]
    exact hs _
  refine ((T).existsUnique_add_extension_iff (interiorCycleLimit e) h S (Q).classOf).trans ?_
  refine forall_congr' fun J => exists_congr fun I => ?_
  change ((projection U d (OrderDual.ofDual I)).comp (interiorCycleLimit e)).ker ≤
    ((Q).map J).ker ↔ _
  rw [modulusFamily_ker, projection_comp_interiorCycleLimit]
  rfl

variable (hf : ∀ I, ∃ J, modulusRelations q p J ≤ (interiorCycle e I).ker)
    (hg : ∀ J, ∃ I, (interiorCycle e I).ker ≤ modulusRelations q p J)

include hs hf hg in
/-- Topological comparison induced by cycles when the two filtrations
of relations refine one another. -/
def modulusInteriorEquiv : (S).inverseLimit ≃ₜ+ classGroup U d := by
  refine (S).addEquivOfCofinalKernels (Q).classOf (modulusFamily_surjective q p)
    T (interiorCycleLimit e) ?_ ?_ ?_
  · intro i
    change Function.Surjective ((projection U d (OrderDual.ofDual i)).comp (interiorCycleLimit e))
    rw [projection_comp_interiorCycleLimit]
    exact hs _
  · intro i
    obtain ⟨J, hJ⟩ := hf (OrderDual.ofDual i)
    refine ⟨OrderDual.toDual J, ?_⟩
    change ((Q).map (OrderDual.toDual J)).ker ≤
      ((projection U d (OrderDual.ofDual i)).comp (interiorCycleLimit e)).ker
    rw [modulusFamily_ker, projection_comp_interiorCycleLimit]
    exact hJ
  · intro j
    obtain ⟨I, hI⟩ := hg (OrderDual.ofDual j)
    refine ⟨OrderDual.toDual I, ?_⟩
    change ((projection U d I).comp (interiorCycleLimit e)).ker ≤ ((Q).map j).ker
    rw [modulusFamily_ker, projection_comp_interiorCycleLimit]
    exact hI

theorem modulusInteriorEquiv_classOf (a : ZeroCycle U.toScheme) :
    modulusInteriorEquiv q p e hs hf hg ((Q).classOf a) = interiorCycleLimit e a := by
  unfold modulusInteriorEquiv
  exact InverseSystem.addEquivOfCofinalKernels_apply _ _ _ _ _ _ _ _ _

theorem modulusInteriorEquiv_symm_cycle (a : ZeroCycle U.toScheme) :
    (modulusInteriorEquiv q p e hs hf hg).symm (interiorCycleLimit e a) = (Q).classOf a :=
  (modulusInteriorEquiv q p e hs hf hg).symm_apply_eq.mpr
    (modulusInteriorEquiv_classOf q p e hs hf hg a).symm

end HigherDimensionalClassFieldTheory.KatoSaito
