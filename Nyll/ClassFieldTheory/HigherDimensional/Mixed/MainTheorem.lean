/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormClassification

/-! # Wiesend's main theorem for flat arithmetic schemes -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (hX : IsRegular X) (z : Spec (.of Ω) ⟶ X)

include hX in
/-- The arithmetic norm index divides the rank of the original cover. -/
theorem norm_index_dvd_finrank [IsIntegral X] [IsDominant p]
    (W : FiniteEtale X) [ConnectedSpace W.left] (y : Spec (.of L) ⟶ W.left) :
    Nat.card (Classes p ⧸ normSubgroup p W) ∣
      W.hom.finrank ((y ≫ W.hom) (IsLocalRing.closedPoint L)) := by
  let x := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨e, -⟩ := normSubgroup_quotient p hX x W y
  rw [Nat.card_congr (e.toEquiv.trans Additive.toMul), ← Subgroup.index_eq_card]
  exact abelianFundamentalGroupHom_index_dvd_finrank y (show W.left ⟶ X from W.hom) x

/-- **Kerz–Schmidt, Theorem 8.1** in full. The norm group is defined
as an actual image and the pointed isomorphism uses the arithmetic
Frobenius convention. No ramification condition is imposed at infinity. -/
theorem arithmetic_class_field_theory [ConnectedSpace X] [Flat p] :
    let _ := integral_of_connected_regular hX
    ArithmeticSequence p z ∧
    (∀ W : FiniteEtale X, ConnectedSpace W.left →
      ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
        Nonempty (W ⟶ V) ∧ normSubgroup p V = normSubgroup p W ∧
        (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
          Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
        RealizesQuotient z (reciprocity p z) (normSubgroup p W) V) ∧
    (∀ N : AddSubgroup (Classes p),
      (∃ V : FiniteEtale X, ConnectedSpace V.left ∧ normSubgroup p V = N) ↔
        IsOpen (N : Set (Classes p))) ∧
    (∀ N : AddSubgroup (Classes p), IsOpen (N : Set (Classes p)) →
      Finite (Classes p ⧸ N)) := by
  have := integral_of_connected_regular hX
  have := p.arithmetic_dominant
  exact ⟨arithmetic_reciprocity p hX z,
    fun W _ => exists_maximal_abelian_norm_subcover p hX z W, norm_iff p hX,
    finite_quotient_of_isOpen p hX⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
