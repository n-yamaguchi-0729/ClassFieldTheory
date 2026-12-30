/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.WildMonodromy
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricSequence
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The abelian tame fundamental group and its reciprocity map -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "N" => AddSubgroup.toSubgroup' (wildMonodromy p z)

/-- The abelian tame fundamental group, defined by killing the wild
inertia of all normalized closed curves in the topological abelianization. -/
abbrev TameAbelian := G ⧸ N

instance isClosed_wildMonodromy : IsClosed (N : Set G) :=
  AddSubgroup.isClosed_topologicalClosure (AddSubgroup.closure (wildGenerators p z))

instance totallyDisconnected_tameAbelian : TotallyDisconnectedSpace (TameAbelian p z) := by
  have : TotallyDisconnectedSpace G :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  exact ProCGroups.totallyDisconnectedSpace_quotient_closedNormal N (isClosed_wildMonodromy p z)

/-- Projection from the full abelianization. -/
def toTame : G →ₜ* TameAbelian p z where
  toMonoidHom := QuotientGroup.mk' N
  continuous_toFun := QuotientGroup.continuous_mk

omit [Finite k] [LocallyOfFiniteType p] in
theorem surjective_toTame : Function.Surjective (toTame p z) :=
  QuotientGroup.mk'_surjective _

omit [Finite k] [LocallyOfFiniteType p] in
theorem toTame_eq_one_iff (g : G) :
    toTame p z g = 1 ↔ Additive.ofMul g ∈ wildMonodromy p z :=
  QuotientGroup.eq_one_iff _

variable [IsSeparated p] [QuasiCompact p]

theorem wildMonodromy_le_degree :
    N ≤ (profiniteDegree p z).toMonoidHom.ker := by
  have h : (wildSubgroup p).map (reciprocity p z) ≤
      (MonoidHom.toAdditiveLeft (profiniteDegree p z).toMonoidHom).ker := by
    rintro _ ⟨a, ha, rfl⟩
    change (profiniteDegree p z (reciprocity p z a).toMul).toAdd = 0
    rw [profiniteDegree_reciprocity, AddMonoidHom.mem_ker.mp (wildSubgroup_le_degree_ker p ha),
      Int.cast_zero]
  intro g hg
  change Additive.ofMul g ∈ wildMonodromy p z at hg
  rw [wildMonodromy_eq] at hg
  exact closure_minimal (t := ((profiniteDegree p z).toMonoidHom.ker : Set G))
    (fun _ ha => h ha) (isClosed_singleton.preimage (profiniteDegree p z).continuous) hg

/-- Arithmetic degree on the tame abelian fundamental group. -/
def tameProfiniteDegree : TameAbelian p z →ₜ* Multiplicative ZHat where
  toMonoidHom := QuotientGroup.lift N (profiniteDegree p z).toMonoidHom
    (wildMonodromy_le_degree p z)
  continuous_toFun := continuous_coinduced_dom.2 (profiniteDegree p z).continuous

@[simp]
theorem tameProfiniteDegree_toTame (g : G) :
    tameProfiniteDegree p z (toTame p z g) = profiniteDegree p z g := rfl

/-- The tame reciprocity map is induced on both quotients. -/
def tameReciprocity : TameClasses p →+ Additive (TameAbelian p z) :=
  QuotientAddGroup.lift _ ((toTame p z).toMonoidHom.toAdditive.comp (reciprocity p z)) (by
    intro a ha
    apply (toTame_eq_one_iff p z _).mpr
    rw [wildMonodromy_eq]
    exact AddSubgroup.le_topologicalClosure _ ⟨a, ha, rfl⟩)

@[simp]
theorem tameReciprocity_mk (a : Classes p) :
    tameReciprocity p z (tameQuotient p a) =
      Additive.ofMul (toTame p z (reciprocity p z a).toMul) := rfl

theorem tameDegree_reciprocity (a : TameClasses p) :
    (tameProfiniteDegree p z (tameReciprocity p z a).toMul).toAdd = (tameDegree p a : ZHat) := by
  obtain ⟨b, rfl⟩ := surjective_tameQuotient p a
  exact profiniteDegree_reciprocity p z b

theorem dense_tameReciprocity [Smooth p] : DenseRange (tameReciprocity p z) := by
  have hs : Function.Surjective (toTame p z).toMonoidHom.toAdditive := surjective_toTame p z
  have hc : Continuous (toTame p z).toMonoidHom.toAdditive := (toTame p z).continuous
  exact DenseRange.of_comp (g := tameQuotient p)
    (hs.denseRange.comp (dense_reciprocity p z) hc)

end HigherDimensionalClassFieldTheory.Wiesend
