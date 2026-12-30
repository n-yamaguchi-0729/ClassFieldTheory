/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Obstruction
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenDetection
public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricExact
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Geometric class field theory when the degree-zero part is compact -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)

local notation "ρ" => reciprocity p z
local notation "δ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (profiniteDegree p z))

/-- The geometric assertions in Theorem 8.2 for a class group with
trivial connected component. The kernel of the arithmetic projection
carries the subspace topology. -/
structure GeometricSequence : Prop where
  /-- Reciprocity separates classes. -/
  injective : Function.Injective ρ
  /-- Its image consists of elements of integral degree. -/
  exact : Function.Exact ρ (degreeObstruction p z)
  /-- The obstruction takes every value. -/
  surjective : Function.Surjective (degreeObstruction p z)
  /-- The degree-zero restriction is a topological group isomorphism. -/
  degreeZero : ∃ e : (degree p).ker ≃ₜ+ (δ).ker, ∀ a, (e a).val = ρ a.val

omit [IsSeparated p] in
theorem GeometricSequence.component_eq_bot (h : GeometricSequence p z) :
    AddSubgroup.connectedComponentOfZero (Classes p) = ⊥ := by
  apply bot_unique
  intro a ha
  exact h.injective ((AddMonoidHom.mem_ker.mp (component_le_reciprocity_ker p z ha)).trans
    (map_zero ρ).symm)

theorem geometricSequence_of_compact (hi : Function.Injective ρ)
    (hk : IsCompact ((degree p).ker : Set (Classes p))) :
    GeometricSequence p z := by
  have : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(z)) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  obtain ⟨t, ht⟩ := exists_positive_cycle p
  have ht' : 0 < degree p (cycles p t) := by rwa [degree_cycles]
  exact ⟨hi, exact_of_compact_degree_zero (degree p) ρ (profiniteDegree p z)
      (profiniteDegree_reciprocity p z) (continuous_reciprocity p z) (dense_reciprocity p z) hk ht',
    degreeObstruction_surjective p z,
    exists_degree_zero_equiv (degree p) ρ (profiniteDegree p z)
      (profiniteDegree_reciprocity p z) (continuous_reciprocity p z) hi
      (dense_reciprocity p z) hk ht'⟩

end HigherDimensionalClassFieldTheory.Wiesend
