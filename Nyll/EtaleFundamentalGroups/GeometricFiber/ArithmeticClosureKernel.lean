/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic

/-! # Independence of the abelian arithmetic kernel from the closure -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {k L Ω : Type u} [Field k] [Finite k] [Field L] [Algebra k L]
    [IsSepClosure k L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (z : Spec (.of Ω) ⟶ X)

private theorem le_ker (K : Type u) [Field K] [Algebra k K]
    [IsSepClosure k K] [IsSepClosed K] :
    (abelianArithmetic k L p z).toMonoidHom.ker ≤
      (abelianArithmetic k K p z).toMonoidHom.ker := by
  intro a ha
  have h : abelianFundamentalGroupHom z p (ξ k L) a = 1 :=
    (map_eq_one_iff (finiteFieldAbelianEquiv k L).symm
      (finiteFieldAbelianEquiv k L).symm.injective).mp ha
  have he := abelianFundamentalGroupHom_comp z p (ξ k L) (𝟙 _) (ξ k K)
  rw [Category.comp_id] at he
  change (finiteFieldAbelianEquiv k K).symm
    (abelianFundamentalGroupHom z p (ξ k K) a) = 1
  rw [← he]
  change (finiteFieldAbelianEquiv k K).symm
    (abelianFundamentalGroupHom (ξ k L) (𝟙 _) (ξ k K)
      (abelianFundamentalGroupHom z p (ξ k L) a)) = 1
  rw [h, map_one, map_one]

/-- The kernel of the arithmetic projection on the abelianization is
literally independent of the separable closure used for its target. -/
theorem abelianArithmetic_ker_eq (K : Type u) [Field K] [Algebra k K]
    [IsSepClosure k K] [IsSepClosed K] :
    (abelianArithmetic k L p z).toMonoidHom.ker =
      (abelianArithmetic k K p z).toMonoidHom.ker :=
  le_antisymm (le_ker p z K) (le_ker p z L)

end AlgebraicGeometry.FiniteEtale
