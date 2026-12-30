/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Classification
import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianDomination
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # Norms and the maximal abelian subcover

The covering upstairs need only be connected. Its subgroup in the full
fundamental group need not be normal. In particular we use a chosen
point of its fibre when passing to a stabilizer.
-/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] (hp : IsProjectiveMorphism p)
  (W : FiniteEtale X) [ConnectedSpace W.left]

include hp

/-- A connected cover, possibly non-Galois, dominates an abelian Galois
cover if and only if its norm subgroup is contained in the latter's. -/
theorem connected_hom_iff_norm_le (V : FiniteEtale X) [IsGalois V]
    [IsMulCommutative (Aut V)] :
    Nonempty (W ⟶ V) ↔ normSubgroup p W ≤ normSubgroup p V := by
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := (W.left.algClosedPoint (Classical.arbitrary W.left)).hom
  let v := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  have : ConnectedSpace ((𝟭 Scheme).obj W.left) := inferInstanceAs (ConnectedSpace W.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (W.hom ≫ p)
  have : ConnectedSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (ConnectedSpace V.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (V.hom ≫ p)
  have hW := isClassFieldTheory_integral (W.hom ≫ p) (hp.precomp_of_isFinite W.hom) y
  have hV := isClassFieldTheory_integral (V.hom ≫ p) (hp.precomp_of_isFinite V.hom) v
  refine Iff.trans ?_ ((isClassFieldTheory_integral p hp z).norm_le_iff_abelian_image_le
    hW.hasReciprocityImage W.hom rfl hV.hasReciprocityImage V.hom rfl).symm
  exact hom_iff_abelian_range_le z W y V v

/-- Kerz–Schmidt 8.2, norm theorem for smooth projective varieties.
The abelian subcover has the same norm group as the original cover and
dominates every abelian subcover of it. Its deck group is the finite
quotient by the norms from the original cover. -/
theorem exists_maximal_abelian_subcover :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      Nonempty (W ⟶ V) ∧ normSubgroup p V = normSubgroup p W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
      Nonempty (Aut V ≃* Multiplicative (ChowZero p ⧸ normSubgroup p W)) := by
  have := finite_norm_quotient p hp W
  obtain ⟨V, hV, hc, he, e⟩ := exists_abelianCover_of_finite_index p hp (normSubgroup p W)
  refine ⟨V, hV, hc, (connected_hom_iff_norm_le p hp W V).mpr he.ge, he, ?_, e⟩
  intro T hT hcomm
  rw [connected_hom_iff_norm_le p hp W T, nonempty_hom_iff_norm_le p hp V T, he]

end HigherDimensionalClassFieldTheory
