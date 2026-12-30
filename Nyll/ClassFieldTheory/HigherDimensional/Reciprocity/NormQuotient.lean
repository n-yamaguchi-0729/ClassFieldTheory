/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Density.IntegralDegree
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGeometricHom
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverDegree
public import Nyll.SchemeTheory.Cycles.Zero.FinitePushQuotient
public import Nyll.ProCGroups.Abelian.DenseQuotient

/-! # Norm subgroups in unramified class field theory -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.IsClassFieldTheory

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [IsProper p] {x : Spec (.of Ω) ⟶ X}
    {q : Y ⟶ Spec (.of k)} [IsProper q] {y : Spec (.of L) ⟶ Y}
    (hp : IsClassFieldTheory p x) (hq : HasReciprocityImage q y)

section Proper

variable (f : Y ⟶ X) [IsProper f] (h : f ≫ p = q)

local notation "N₀" => AddMonoidHom.range (ChowZero.push q p f h)
local notation "πab" => abelianFundamentalGroupHom y f x
local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom πab)
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(x)

include hp hq in
/-- A class is a norm exactly when its reciprocity element lifts through
the induced map of abelianized fundamental groups. Only the image theorem
is needed upstairs. -/
theorem mem_norm_iff (a : ChowZero p) :
    a ∈ N₀ ↔ (reciprocity p x a).toMul ∈ R := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨(reciprocity q y b).toMul, reciprocity_push q y p x f h b⟩
  · rintro ⟨g, hg⟩
    change πab g = (reciprocity p x a).toMul at hg
    have hu := (hp.mem_range _).mp
      (show (reciprocity p x a).toMul ∈ (reciprocity p x).toMultiplicativeLeft.range from
        ⟨Multiplicative.ofAdd a, rfl⟩)
    rw [← hg, abelianArithmetic_map q y p x f h] at hu
    obtain ⟨b, hb⟩ := (hq.mem_range g).mpr hu
    refine ⟨b.toAdd, hp.injective (Additive.toMul.injective ?_)⟩
    exact (reciprocity_push q y p x f h b.toAdd).symm.trans ((congrArg πab hb).trans hg)

/-- Reciprocity identifies the cokernel of proper pushforward with the
cokernel on topological abelianizations. A nonempty proper source gives a
class of positive degree in the image. The resulting finite Chow quotient
maps onto the target by density. -/
noncomputable def normQuotientEquiv : (ChowZero p ⧸ N₀) ≃+ Additive (G ⧸ R) := by
  have := hp.finite
  have : Finite (ChowZero p ⧸ N₀) := ChowZero.finite_quotient_push q p f h
  have : IsClosed (R : Set G) := (isCompact_range (πab).continuous).isClosed
  refine quotientEquivOfDense (reciprocity p x) hp.dense N₀ R ?_
  apply AddSubgroup.ext
  intro a
  rw [hp.mem_norm_iff hq f h]
  exact (QuotientGroup.eq_one_iff (N := R) (reciprocity p x a).toMul).symm

/-- The quotient equivalence takes a class to its actual Artin symbol. -/
@[simp]
theorem normQuotientEquiv_mk (a : ChowZero p) :
    hp.normQuotientEquiv hq f h (QuotientAddGroup.mk' N₀ a) =
      Additive.ofMul (QuotientGroup.mk' R (reciprocity p x a).toMul) := by
  have := hp.finite
  have : Finite (ChowZero p ⧸ N₀) := ChowZero.finite_quotient_push q p f h
  have : IsClosed (R : Set G) := (isCompact_range (πab).continuous).isClosed
  unfold normQuotientEquiv
  apply quotientEquivOfDense_mk

end Proper

include hp hq in
/-- The norm index for a connected finite étale cover divides its rank. -/
theorem norm_index_dvd_finrank (f : Y ⟶ X) [IsFiniteEtale f] (h : f ≫ p = q) :
    Nat.card (ChowZero p ⧸ (ChowZero.push q p f h).range) ∣
      f.finrank ((y ≫ f) (IsLocalRing.closedPoint L)) := by
  rw [Nat.card_congr ((hp.normQuotientEquiv hq f h).toEquiv.trans Additive.toMul),
    ← Subgroup.index_eq_card]
  exact abelianFundamentalGroupHom_index_dvd_finrank y f x

end HigherDimensionalClassFieldTheory.IsClassFieldTheory
