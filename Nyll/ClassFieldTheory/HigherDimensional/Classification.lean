/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Existence
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # Classification by norm subgroups, including pointed uniqueness -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hp : IsProjectiveMorphism p) (x : Spec (.of Ω) ⟶ X)
    (W V : FiniteEtale X) [IsGalois W] [IsGalois V]

include hp

private theorem normSubgroup_le_iff_image_le
    {L M : Type u} [Field L] [IsSepClosed L] [Field M] [IsSepClosed M]
    (y : Spec (.of L) ⟶ W.left) (v : Spec (.of M) ⟶ V.left) :
    normSubgroup p W ≤ normSubgroup p V ↔
      (abelianFundamentalGroupHom (Y := X) y W.hom x).toMonoidHom.range ≤
        (abelianFundamentalGroupHom (Y := X) v V.hom x).toMonoidHom.range := by
  have : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  have : ConnectedSpace ((𝟭 Scheme).obj W.left) := inferInstanceAs (ConnectedSpace W.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (W.hom ≫ p)
  have : ConnectedSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (ConnectedSpace V.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (V.hom ≫ p)
  have hW := isClassFieldTheory_integral (W.hom ≫ p) (hp.precomp_of_isFinite W.hom) y
  have hV := isClassFieldTheory_integral (V.hom ≫ p) (hp.precomp_of_isFinite V.hom) v
  exact (isClassFieldTheory_integral p hp x).norm_le_iff_abelian_image_le
    hW.hasReciprocityImage W.hom rfl hV.hasReciprocityImage V.hom rfl

variable [IsMulCommutative (Aut V)]

/-- An abelian Galois cover is dominated by a Galois cover precisely when
its norm subgroup contains that of the latter. -/
theorem nonempty_hom_iff_norm_le :
    Nonempty (W ⟶ V) ↔ normSubgroup p W ≤ normSubgroup p V := by
  have : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := (W.left.algClosedPoint (Classical.arbitrary W.left)).hom
  let v := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  exact (abelianCover_nonempty_hom_iff z W y V v).trans
    (normSubgroup_le_iff_image_le p hp z W V y v).symm

variable [IsMulCommutative (Aut W)]

/-- Equality of norm subgroups determines a unique pointed isomorphism
of connected abelian covers, for any choice of points above a common point. -/
theorem existsUnique_iso_of_norm_eq (h : normSubgroup p W = normSubgroup p V)
    (a : (fiber x).obj W) (b : (fiber x).obj V) :
    ∃! e : W ≅ V, (fiber x).map e.hom a = b := by
  have : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let y := (W.left.algClosedPoint (Classical.arbitrary W.left)).hom
  let v := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  exact abelianCover_existsUnique_iso_of_range_eq x W y V v (le_antisymm
    ((normSubgroup_le_iff_image_le p hp x W V y v).mp h.le)
    ((normSubgroup_le_iff_image_le p hp x V W v y).mp h.ge)) a b

/-- Two abelian Galois covers are isomorphic exactly when their Chow norm
subgroups coincide. -/
theorem nonempty_iso_iff_norm_eq :
    Nonempty (W ≅ V) ↔ normSubgroup p W = normSubgroup p V := by
  constructor
  · rintro ⟨e⟩
    exact le_antisymm ((nonempty_hom_iff_norm_le p hp W V).mp ⟨e.hom⟩)
      ((nonempty_hom_iff_norm_le p hp V W).mp ⟨e.inv⟩)
  · intro h
    let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
    obtain ⟨e, _, _⟩ := existsUnique_iso_of_norm_eq p hp z W V h
      (Classical.arbitrary _) (Classical.arbitrary _)
    exact ⟨e⟩

end HigherDimensionalClassFieldTheory
