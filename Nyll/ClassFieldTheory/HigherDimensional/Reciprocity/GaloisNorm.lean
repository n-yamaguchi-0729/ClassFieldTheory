/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.NormQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GaloisAbelianCokernel
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # The zero-cycle norm index theorem for finite étale Galois covers -/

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
    (f : Y ⟶ X) [IsFiniteEtale f] (h : f ≫ p = q)

local notation "N" => AddMonoidHom.range (ChowZero.push q p f h)
local notation "W" => FiniteEtale.mk f

/-- A finite étale Galois cover gives a norm quotient canonically isomorphic
to the abelianization of the deck group. This applies to nonabelian covers. -/
noncomputable def galoisNormEquiv (hW : IsGalois W) :
    (ChowZero p ⧸ N) ≃+ Additive (Group.Abelianization (Aut W)) :=
  (hp.normQuotientEquiv hq f h).trans
    (MulEquiv.toAdditive (galoisAbelianCokernelEquiv y f x hW))

/-- Compute a norm class using any representative of its reciprocity element
and any geometric point of the cover above the base point. -/
theorem galoisNormEquiv_mk (hW : IsGalois W) (a : ChowZero p)
    (w : (fiber x).obj W) (g : π₁ᵉᵗ(x))
    (hg : TopologicalAbelianization.mk _ g = (reciprocity p x a).toMul) :
    hp.galoisNormEquiv hq f h hW (QuotientAddGroup.mk' N a) =
      Additive.ofMul (Group.Abelianization.of
        (EtaleFundamentalGroups.finiteEtaleGaloisCoverQuotientMonoidHom x W hW w g).unop⁻¹) := by
  rw [galoisNormEquiv, AddEquiv.trans_apply, normQuotientEquiv_mk, ← hg]
  exact congrArg Additive.ofMul (galoisAbelianCokernelEquiv_mk y f x hW w g)

end HigherDimensionalClassFieldTheory.IsClassFieldTheory
