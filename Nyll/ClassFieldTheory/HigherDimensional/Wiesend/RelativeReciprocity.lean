/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeMonodromy
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameReciprocity
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The relative tame abelian fundamental group and its reciprocity map -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X R : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R) (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "N" => AddSubgroup.toSubgroup' (relativeMonodromy p g z)

/-- The relative tame abelian fundamental group, defined by killing the wild
inertia of finite curve tests with centre on the base in the topological abelianization. -/
abbrev RelativeAbelian := G ⧸ N

instance isClosed_relativeMonodromy : IsClosed (N : Set G) :=
  AddSubgroup.isClosed_topologicalClosure (AddSubgroup.closure (relativeGenerators p g z))

instance totallyDisconnected_relativeAbelian :
    TotallyDisconnectedSpace (RelativeAbelian p g z) := by
  have : TotallyDisconnectedSpace G :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  exact ProCGroups.totallyDisconnectedSpace_quotient_closedNormal N
    (isClosed_relativeMonodromy p g z)

/-- Projection from the full abelianization. -/
def toRelative : G →ₜ* RelativeAbelian p g z where
  toMonoidHom := QuotientGroup.mk' N
  continuous_toFun := QuotientGroup.continuous_mk

omit [Finite k] [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] in
theorem surjective_toRelative : Function.Surjective (toRelative p g z) :=
  QuotientGroup.mk'_surjective _

omit [Finite k] [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] in
theorem toRelative_eq_one_iff (u : G) :
    toRelative p g z u = 1 ↔ Additive.ofMul u ∈ relativeMonodromy p g z :=
  QuotientGroup.eq_one_iff _

theorem relativeMonodromy_le_degree :
    N ≤ (profiniteDegree p z).toMonoidHom.ker :=
  fun _ ha => wildMonodromy_le_degree p z (relativeMonodromy_le p g z ha)

/-- Arithmetic degree on the relative tame abelian fundamental group. -/
def relativeProfiniteDegree : RelativeAbelian p g z →ₜ* Multiplicative ZHat where
  toMonoidHom := QuotientGroup.lift N (profiniteDegree p z).toMonoidHom
    (relativeMonodromy_le_degree p g z)
  continuous_toFun := continuous_coinduced_dom.2 (profiniteDegree p z).continuous

@[simp]
theorem relativeProfiniteDegree_toRelative (u : G) :
    relativeProfiniteDegree p g z (toRelative p g z u) = profiniteDegree p z u := rfl

/-- The relative reciprocity map is induced on both quotients. -/
def relativeReciprocity : RelativeClasses p g →+ Additive (RelativeAbelian p g z) :=
  QuotientAddGroup.lift _ ((toRelative p g z).toMonoidHom.toAdditive.comp (reciprocity p z)) (by
    intro a ha
    apply (toRelative_eq_one_iff p g z _).mpr
    rw [relativeMonodromy_eq]
    exact AddSubgroup.le_topologicalClosure _ ⟨a, ha, rfl⟩)

@[simp]
theorem relativeReciprocity_mk (a : Classes p) :
    relativeReciprocity p g z (relativeQuotient p g a) =
      Additive.ofMul (toRelative p g z (reciprocity p z a).toMul) := rfl

theorem continuous_relativeReciprocity : Continuous (relativeReciprocity p g z) :=
  continuous_coinduced_dom.2 ((toRelative p g z).continuous.comp (continuous_reciprocity p z))

theorem relativeDegree_reciprocity (a : RelativeClasses p g) :
    (relativeProfiniteDegree p g z (relativeReciprocity p g z a).toMul).toAdd =
      (relativeDegree p g a : ZHat) := by
  obtain ⟨b, rfl⟩ := surjective_relativeQuotient p g a
  exact profiniteDegree_reciprocity p z b

theorem dense_relativeReciprocity [Smooth p] : DenseRange (relativeReciprocity p g z) := by
  have hs : Function.Surjective (toRelative p g z).toMonoidHom.toAdditive :=
    surjective_toRelative p g z
  have hc : Continuous (toRelative p g z).toMonoidHom.toAdditive := (toRelative p g z).continuous
  exact DenseRange.of_comp (g := relativeQuotient p g)
    (hs.denseRange.comp (dense_reciprocity p z) hc)

end HigherDimensionalClassFieldTheory.Wiesend
