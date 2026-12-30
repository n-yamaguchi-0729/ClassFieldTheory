/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Functoriality
public import Nyll.SchemeTheory.Cycles.Zero.Pushforward
public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue

/-! # Frobenius at closed points and the residue degree of a morphism -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (z : Spec (.of Ω) ⟶ X)

/-- The class of arithmetic Frobenius in the abelianized étale fundamental
group. Its exponent is the absolute size of the point's residue field. -/
def closedPointFrobenius (x : closedPoints X) [Finite (X.residueField x.val)] :
    TopologicalAbelianization π₁ᵉᵗ(z) :=
  fieldPointFrobenius z (E := X.residueField x.val) (X.fromSpecResidueField x.val)

/-- A finite-field-valued point over a closed point contributes its residue degree. -/
theorem closedPointFrobenius_power (x : closedPoints X) [Finite (X.residueField x.val)]
    {F : Type u} [Field F] [Finite F] (a : X.residueField x.val ⟶ .of F) :
    let := a.hom.toAlgebra
    fieldPointFrobenius z (E := F) (Spec.map a ≫ X.fromSpecResidueField x.val) =
      closedPointFrobenius z x ^ Module.finrank (X.residueField x.val) F := by
  intro alg
  exact fieldPointFrobenius_extension z (E := X.residueField x.val)
    (X.fromSpecResidueField x.val) (F := F)

/-- Pushforward of a Frobenius class under a scheme morphism is the power
of the image Frobenius given by the extension of residue fields. -/
theorem closedPointFrobenius_map (f : X ⟶ Y) [JacobsonSpace Y] [LocallyOfFiniteType f]
    (y : Spec (.of Ω') ⟶ Y) (x : closedPoints X) [Finite (X.residueField x.val)]
    [Finite (Y.residueField (f.onClosedPoints x).val)] :
    abelianFundamentalGroupHom z f y (closedPointFrobenius z x) =
      closedPointFrobenius y (f.onClosedPoints x) ^ f.residueDegree x.val := by
  rw [closedPointFrobenius, fieldPointFrobenius_map,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f]
  exact closedPointFrobenius_power y (f.onClosedPoints x)
    (F := X.residueField x.val) (f.residueFieldMap x.val)

end AlgebraicGeometry.FiniteEtale
