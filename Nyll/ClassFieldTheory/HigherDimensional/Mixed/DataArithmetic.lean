/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataArithmeticPrimary
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataPrimaryAssembly
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticReciprocity

/-! # Kerz–Schmidt 5.1 over the integers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

variable [IsIntegral X] (hX : IsRegular X)

include hX in
/-- Without any boundedness or ramification hypothesis. -/
theorem AbelianDatum.realizable_of_dominant [IsDominant p] (h : AbelianDatum p D) :
    D.Realizable := by
  have := isNormal_of_isRegular X hX
  let z := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨C, -, ho⟩ := exists_open_horizontal p z
  apply h.realizable_of_open_curve z C ho
  intro ℓ hℓ
  exact (h.primary hℓ).realizable_primary_of_dominant hX hℓ
    (SplittingRule.HasPoints.isPrimary h.points hℓ)

namespace CoveringData

theorem existsUnique_abelian [IsNormal X] (A : CoveringData p) (ha : A.IsAbelian)
    (z : Spec (.of Ω) ⟶ X) (he : A.points.rule.Realizable) :
    ∃! N : OpenNormalSubgroup π₁ᵉᵗ(z), A.Realizes N ∧
      IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup) := by
  obtain ⟨N, hn⟩ := he _ z
  have h := (A.realizes_iff_fits N).mpr hn
  exact ⟨N, ⟨h, (A.isAbelian_iff.mp ha).abelian_realization hn⟩,
    fun M hm => A.unique M N hm.1 h⟩

omit [IsIntegral X] in
/-- **Theorem 5.1**, flat case. Simultaneous equality on every
point and every normalized curve, with abelian quotient. -/
theorem arithmetic_abelian_realization [ConnectedSpace X] [Flat p]
    (A : CoveringData p) (ha : A.IsAbelian) (hX : IsRegular X)
    (z : Spec (.of Ω) ⟶ X) :
    letI := integral_of_connected_regular hX
    ∃! N : OpenNormalSubgroup π₁ᵉᵗ(z), A.Realizes N ∧
      IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup) := by
  have := integral_of_connected_regular hX
  have := isNormal_of_isRegular X hX
  have := p.arithmetic_dominant
  exact A.existsUnique_abelian ha z ((A.isAbelian_iff.mp ha).realizable_of_dominant hX)

end CoveringData

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
