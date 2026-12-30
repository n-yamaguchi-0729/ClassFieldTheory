/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Spectrum
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic

/-! # Residue degrees and the arithmetic projection of the Frobenius class -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {k : Type u} [Field k] [Finite k]
    (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (z : Spec (.of Ω) ⟶ X)

/-- Projection of the Frobenius of a closed point to the absolute Galois group
of the ground field, with no geometric connectedness hypothesis. -/
theorem abelianArithmetic_closedPointFrobenius (x : closedPoints X) :
    let := Fintype.ofFinite k
    let := p.finite_residueField_of_closed x
    abelianArithmetic k κ p z (closedPointFrobenius z x) =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ p.residueDegree x.val := by
  intro fin hx
  have := Scheme.Hom.finite_residueField_of_closed (𝟙 (Spec (.of k))) (p.onClosedPoints x)
  apply (finiteFieldAbelianEquiv k κ).injective
  change finiteFieldAbelianEquiv k κ ((finiteFieldAbelianEquiv k κ).symm
    (abelianFundamentalGroupHom z p (ξ k κ) (closedPointFrobenius z x))) = _
  rw [ContinuousMulEquiv.apply_symm_apply, closedPointFrobenius_map,
    closedPointFrobenius_spec, fieldPointFrobenius_id, map_pow, finiteFieldAbelianEquiv_apply]

end AlgebraicGeometry.FiniteEtale
