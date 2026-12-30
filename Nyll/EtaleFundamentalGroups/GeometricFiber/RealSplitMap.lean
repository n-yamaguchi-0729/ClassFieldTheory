/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RealInertia
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianComposition

/-! # Functoriality of the real-split abelian fundamental group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] IsAlgClosed.ulift

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (z : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (y : Spec (.of L) ⟶ Y)

theorem map_realSymbol {x : Spec (.of (ULift.{u} ℂ)) ⟶ X} (hx : IsRealPoint x) :
    abelianFundamentalGroupHom z f y (realSymbol hx z) = realSymbol (hx.comp f) y := by
  have he : abelianFundamentalGroupHom x (𝟙 X) z
      (TopologicalAbelianization.mk _ (realConjugation hx)) = realSymbol hx z := by
    rw [realSymbol_map]
    congr 1
  rw [← he]
  change ((abelianFundamentalGroupHom z f y).comp (abelianFundamentalGroupHom x (𝟙 X) z))
    (TopologicalAbelianization.mk _ (realConjugation hx)) = _
  rw [abelianFundamentalGroupHom_comp, Category.id_comp, realSymbol_map]

theorem realInertia_le_comap :
    realInertia z ≤ (realInertia y).comap
      (abelianFundamentalGroupHom z f y).toMonoidHom.toAdditive := by
  rw [realInertia_le_iff _ _ ((isClosed_realInertia y).preimage
    (show Continuous (abelianFundamentalGroupHom z f y).toMonoidHom.toAdditive from
      (abelianFundamentalGroupHom z f y).continuous))]
  intro x hx
  change Additive.ofMul (abelianFundamentalGroupHom z f y (realSymbol hx z)) ∈ realInertia y
  rw [map_realSymbol]
  exact realSymbol_mem_realInertia y _

/-- The map on the quotient in which all real points split. -/
def realSplitMap : RealSplitAbelian z →+ RealSplitAbelian y :=
  QuotientAddGroup.map _ _ _ (realInertia_le_comap z f y)

@[simp]
theorem realSplitMap_mk (a : Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :
    realSplitMap z f y (QuotientAddGroup.mk' (realInertia z) a) =
      QuotientAddGroup.mk' (realInertia y)
        (Additive.ofMul (abelianFundamentalGroupHom z f y a.toMul)) := rfl

theorem continuous_realSplitMap : Continuous (realSplitMap z f y) := by
  apply (QuotientAddGroup.isQuotientMap_mk (realInertia z)).continuous_iff.mpr
  exact (QuotientAddGroup.isQuotientMap_mk (realInertia y)).continuous.comp
    (show Continuous (abelianFundamentalGroupHom z f y).toMonoidHom.toAdditive from
      (abelianFundamentalGroupHom z f y).continuous)

end AlgebraicGeometry.FiniteEtale
