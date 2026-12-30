/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ClassFieldTheory
public import Nyll.GaloisCohomology.ProfiniteIntegers.AdditiveDegreeCompletion
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public meta import Nyll.SchemeTheory.Compat.KernelExact

/-! # Profinite completion of the reciprocity map -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "κ" => AlgebraicClosure k
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => AddMonoidHom.toMultiplicativeLeft (reciprocity p z)
local notation "d" => AddMonoidHom.toMultiplicative (ChowZero.degree p)

local instance : TotallyDisconnectedSpace G :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)

/-- The extension to the completion always exists, with no hypothesis on
the size of the kernel or image of reciprocity. -/
def completedReciprocity :
    AbstractProfiniteCompletion (Multiplicative (ChowZero p)) →ₜ* G :=
  ProCGroups.abstractCompletionHom ρ

/-- The canonical dense map followed by completion evaluates to reciprocity. -/
theorem completedReciprocity_apply (a : ChowZero p) :
    completedReciprocity p z (abstractProfiniteCompletionMapMonoidHom
      (Multiplicative (ChowZero p)) (Multiplicative.ofAdd a)) = (reciprocity p z a).toMul := by
  nyll_kernel_exact ProCGroups.abstractCompletionHom_apply ρ (Multiplicative.ofAdd a)

/-- The completed map is onto as soon as the original image is dense. -/
theorem completedReciprocity_surjective (hd : DenseRange ρ) :
    Function.Surjective (completedReciprocity p z) := by
  nyll_kernel_exact ProCGroups.abstractCompletionHom_surjective ρ hd

/-- Injectivity is preserved under completion if degree zero is finite. -/
theorem completedReciprocity_injective [Finite (ChowZero.degree p).ker]
    (hi : Function.Injective (reciprocity p z)) :
    Function.Injective (completedReciprocity p z) := by
  nyll_kernel_exact additive_degree_completion_injective (ChowZero.degree p)
    (reciprocity p z) (profiniteDegree p z) (profiniteDegree_reciprocity p z)
    (ChowZero.exists_positive_degree p) hi

namespace IsClassFieldTheory

variable {p z} (h : IsClassFieldTheory p z)

/-- Reciprocity identifies the full profinite completion of the Chow group
with the topological abelianization of the étale fundamental group. -/
def completionEquiv : AbstractProfiniteCompletion (Multiplicative (ChowZero p)) ≃ₜ* G := by
  have := h.finite
  exact ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    (completedReciprocity p z).toMonoidHom
    (completedReciprocity p z).continuous
    ⟨completedReciprocity_injective p z h.injective, completedReciprocity_surjective p z h.dense⟩

/-- On each input class the isomorphism gives the prescribed Frobenius product. -/
theorem completionEquiv_apply (a : ChowZero p) :
    h.completionEquiv (abstractProfiniteCompletionMapMonoidHom
      (Multiplicative (ChowZero p)) (Multiplicative.ofAdd a)) = (reciprocity p z a).toMul :=
  completedReciprocity_apply p z a

end IsClassFieldTheory

end HigherDimensionalClassFieldTheory
