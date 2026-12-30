/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.IntegralProjective
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.GaloisNorm
public import Nyll.SchemeTheory.Morphisms.FiniteProjective
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # Norm quotients of smooth projective varieties over finite fields -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : IsProjectiveMorphism p)
    (f : Y ⟶ X) [IsFiniteEtale f]

local notation "N" => AddMonoidHom.range (ChowZero.push (f ≫ p) p f rfl)

/-- For a connected finite étale cover of a smooth projective variety over a
finite field, reciprocity identifies the norm quotient with the cokernel of
the map on abelianized fundamental groups at arbitrary geometric base points. -/
noncomputable def projectiveNormQuotientEquiv [ConnectedSpace Y]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of L) ⟶ Y) :
    (ChowZero p ⧸ N) ≃+ Additive (TopologicalAbelianization π₁ᵉᵗ(x) ⧸
      (abelianFundamentalGroupHom y f x).toMonoidHom.range) := by
  have := isProper_of_isProjectiveMorphism p hp
  have := isIntegral_of_smooth_of_preconnectedSpace (f ≫ p)
  have hq := isClassFieldTheory_integral (f ≫ p) (hp.precomp_of_isFinite f) y
  exact (isClassFieldTheory_integral p hp x).normQuotientEquiv hq.hasReciprocityImage f rfl

/-- The norm theorem for a finite étale Galois cover of a smooth integral
projective variety. The source may acquire additional constants. -/
noncomputable def projectiveGaloisNormEquiv (hW : IsGalois (mk f)) :
    (ChowZero p ⧸ N) ≃+ Additive (Group.Abelianization (Aut (mk f))) := by
  have := isProper_of_isProjectiveMorphism p hp
  have : ConnectedSpace Y := connectedSpace_left_of_isConnected (mk f)
  have := isIntegral_of_smooth_of_preconnectedSpace (f ≫ p)
  let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  have hq := isClassFieldTheory_integral (f ≫ p) (hp.precomp_of_isFinite f) y
  exact (isClassFieldTheory_integral p hp (y ≫ f)).galoisNormEquiv
    hq.hasReciprocityImage f rfl hW

end HigherDimensionalClassFieldTheory
