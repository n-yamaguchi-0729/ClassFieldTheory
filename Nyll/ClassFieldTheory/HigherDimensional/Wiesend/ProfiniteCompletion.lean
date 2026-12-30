/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormClassification
public import Nyll.ProCGroups.Abelian.CompletionCorrespondence
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The geometric open correspondence on the full profinite completion -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p]
    [IsSeparated p] {z : Spec (.of Ω) ⟶ X}

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "η" => topologicalProfiniteCompletionMap (Multiplicative (Classes p))
local notation "ρ" => reciprocity p z

local instance : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(z)) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)

namespace OpenCorrespondence

variable (h : OpenCorrespondence p z)

include h in
omit [IsSeparated p] in
theorem finite_index (U : OpenAddSubgroup (Classes p)) (hf : Finite (Classes p ⧸ U.toAddSubgroup)) :
    Corresponds ρ U.toAddSubgroup :=
  h U ((h.finite_quotient_iff _ U.isOpen).mp hf)

/-- The integral degree can obstruct surjectivity on the original class
group. Completion for the open finite-index subgroups restores it. -/
def profiniteEquiv (h : OpenCorrespondence p z) :
    TopologicalProfiniteCompletion (Multiplicative (Classes p)) ≃ₜ* Π :=
  completionEquivOfCorrespondence ρ (continuous_reciprocity p z)
    (dense_reciprocity p z) h.finite_index

@[simp]
theorem profiniteEquiv_apply (a : Classes p) :
    h.profiniteEquiv (η (Multiplicative.ofAdd a)) = (ρ a).toMul :=
  completionEquivOfCorrespondence_map ρ (continuous_reciprocity p z)
    (dense_reciprocity p z) h.finite_index a

@[simp]
theorem profiniteEquiv_symm_frobenius (x : closedPoints X) :
    let := p.finite_residueField_of_closed x
    h.profiniteEquiv.symm (closedPointFrobenius z x) =
      η (Multiplicative.ofAdd (cycles p (ZeroCycle.point x))) := by
  intro
  apply h.profiniteEquiv.injective
  rw [ContinuousMulEquiv.apply_symm_apply, profiniteEquiv_apply, reciprocity_point]
  rfl

end OpenCorrespondence

end HigherDimensionalClassFieldTheory.Wiesend
