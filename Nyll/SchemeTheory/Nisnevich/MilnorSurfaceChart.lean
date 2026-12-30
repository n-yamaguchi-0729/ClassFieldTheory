/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceAffineJets
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportEtaleStalk
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Examples
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal

/-! # Finite normal compactifications of affine étale charts

For an arithmetic scheme the relative normalization in an integral
normal affine étale chart is finite, and Zariski's main theorem
identifies the chart with an open of this normalization. The common
affine neighbourhood condition passes to the new ambient scheme.
-/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

variable {X Y : Scheme.{u}}

/-- A finite set in the source lies above a finite set in the target. -/
theorem HasCommonAffine.of_affineHom (hX : HasCommonAffine X) (f : Y ⟶ X) [IsAffineHom f] :
    HasCommonAffine Y := by
  intro s hs
  obtain ⟨U, hU, h⟩ := hX _ (hs.image f)
  exact ⟨f ⁻¹ᵁ U, hU.preimage f, fun _ hy => h (Set.mem_image_of_mem _ hy)⟩

variable [IsIntegral X] (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    [IsAffine Y] [IsIntegral Y] [IsNormal Y] [IsNoetherian Y] (f : Y ⟶ X) [Etale f]

include q in
/-- An affine normal integral étale chart extends to a finite dominant
map from a normal integral scheme. -/
theorem exists_finite_normal_chart :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ X) (i : Y ⟶ Z),
      IsIntegral Z ∧ IsNormal Z ∧ IsFinite g ∧ IsDominant g ∧ IsOpenImmersion i ∧ i ≫ g = f := by
  have : LocallyQuasiFinite f := (locallyQuasiFinite_of_etale f).2
  have : IsSeparated f := IsSeparated.of_comp f q
  have hN := isNagataScheme_of_locallyOfFiniteType_over_uliftInt q
  have hY := isNagataScheme_of_locallyOfFiniteType_over_uliftInt (f ≫ q)
  have hf : IsFinite f.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType f hN
  have hn : IsNormal f.normalization := isNormal_normalization f
    (Stacks.AlgebraicGeometry.Normalization.finite_irreducibleComponents_of_isNagataScheme _ hY)
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [Hom.toNormalization_fromNormalization]
    exact ⟨denseRange_of_etale f⟩
  have hd := IsDominant.of_comp f.toNormalization f.fromNormalization
  exact ⟨f.normalization, f.fromNormalization, f.toNormalization, inferInstance, hn, hf, hd,
    inferInstance, Hom.toNormalization_fromNormalization f⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
