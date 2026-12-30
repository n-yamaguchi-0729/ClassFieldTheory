/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricCases
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricSubgroups
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Norm
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Stability of the geometric sequence under connected finite étale covers -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [Smooth p]

/-- Exactness on every connected finite étale cover and for every
geometric base point. This includes the identity covering. -/
def CoverSequences : Prop :=
  ∀ {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ X) [IsFiniteEtale f]
    {L : Type u} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ Y), GeometricSequence (f ≫ p) y

theorem projective_coverSequences [IsProper p] (hp : IsProjectiveMorphism p) :
    CoverSequences p := by
  intro Y _ f _ L _ _ y
  exact projective_geometricSequence (f ≫ p) y (hp.precomp_of_isFinite f)

theorem curve_coverSequences (c : X ⟶ Spec (.of k)) [IsSeparated c] [QuasiCompact c]
    [SmoothOfRelativeDimension 1 c] :
    CoverSequences c := by
  intro Y _ f _ L _ _ y
  have : SmoothOfRelativeDimension 1 (f ≫ c) := smoothOfRelativeDimension_comp 0 1 f c
  have := test_isCurve c f
  exact curve_geometricSequence (f ≫ c) y

namespace CoverSequences

variable [IsIntegral X] {p} (h : CoverSequences p) (x : Spec (.of Ω) ⟶ X)

include h

theorem base : GeometricSequence p x := by
  have : IsFiniteEtale (𝟙 X) := ⟨⟩
  simpa only [Category.id_comp] using h (𝟙 X) x

variable [QuasiCompact p] [IsSeparated p]
    (W : FiniteEtale X) [ConnectedSpace W.left]

theorem norm_open_finite : IsOpen (normSubgroup p W : Set (Classes p)) ∧
    Finite (Classes p ⧸ normSubgroup p W) := by
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := (W.left.algClosedPoint (Classical.arbitrary W.left)).hom
  have : ConnectedSpace ((𝟭 Scheme).obj W.left) := inferInstanceAs (ConnectedSpace W.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (W.hom ≫ p)
  exact (h.base z).norm_open_finite (h W.hom y) W.hom rfl

/-- The target cover is abelian Galois. The source can be any connected cover. -/
theorem hom_iff_norm_le (V : FiniteEtale X) [IsGalois V] [IsMulCommutative (Aut V)] :
    Nonempty (W ⟶ V) ↔ normSubgroup p W ≤ normSubgroup p V := by
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := (W.left.algClosedPoint (Classical.arbitrary W.left)).hom
  let v := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  have : ConnectedSpace ((𝟭 Scheme).obj W.left) := inferInstanceAs (ConnectedSpace W.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (W.hom ≫ p)
  have : ConnectedSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (ConnectedSpace V.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (V.hom ≫ p)
  rw [hom_iff_abelian_range_le z W y V v, normSubgroup, normSubgroup,
    (h.base z).norm_preimage (h W.hom y) W.hom rfl,
    (h.base z).norm_preimage (h V.hom v) V.hom rfl]
  exact (openPreimage_le_iff (reciprocity p z) (dense_reciprocity p z)
    ⟨(abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range,
      isOpen_abelianFundamentalGroupHom_range z W.hom y⟩
    ⟨(abelianFundamentalGroupHom (Y := X) v V.hom z).toMonoidHom.range,
      isOpen_abelianFundamentalGroupHom_range z V.hom v⟩).symm

end CoverSequences

end HigherDimensionalClassFieldTheory.Wiesend
