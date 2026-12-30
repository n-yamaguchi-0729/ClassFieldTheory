/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalization
import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.IntegralBirational

/-! # Independence of the chosen finite normalization -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor

variable {X Y Z : Scheme.{u}} [IsNoetherian X] [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [IsNormal Y] [IsNormal Z] (f : Y ⟶ X) [IsFinite f] (hf : IsBirational f)
    (g : Z ⟶ X) [IsFinite g] (hg : IsBirational g)

omit [IsIntegral X] [IsIntegral Y] [IsIntegral Z] in
include hf hg in
theorem exists_finite_normalization_iso :
    ∃ e : Y ≅ Z, e.hom ≫ g = f := by
  have := LocallyOfFiniteType.isNoetherian f
  have := LocallyOfFiniteType.isNoetherian g
  have h {A : Scheme.{u}} [IsNoetherian A] (U : A.Opens) :
      (irreducibleComponents U).Finite := by
    have : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
    exact NoetherianSpace.finite_irreducibleComponents
  have hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite :=
    fun _ _ => h _
  obtain ⟨hY, a, eY, ha, heY⟩ :=
    exists_normalizationFactorization_of_isIntegralHom_of_isBirational hX f
      (fun _ _ => h _) hf
  obtain ⟨hZ, b, eZ, hb, heZ⟩ :=
    exists_normalizationFactorization_of_isIntegralHom_of_isBirational hX g
      (fun _ _ => h _) hg
  have : IsIso (Y.normalization hY) := (Y.isIso_normalization_iff_isNormal hY).mpr inferInstance
  have : IsIso (Z.normalization hZ) := (Z.isIso_normalization_iff_isNormal hZ).mpr inferInstance
  have : IsIso a := by rw [← heY]; infer_instance
  have : IsIso b := by rw [← heZ]; infer_instance
  refine ⟨(asIso a).symm ≪≫ asIso b, ?_⟩
  change (inv a ≫ b) ≫ g = f
  rw [Category.assoc, hb, ← ha, IsIso.inv_hom_id_assoc]

/-- The congruence at all branches above a point is independent of
the chosen finite normalization. -/
theorem stalkCongruence_of_finite_normalization (I : X.IdealSheafData)
    {d : ℕ} (a : K X.functionField d) (z : closedPoints Z)
    (h : ∀ y : closedPoints Y, f y.val = g z.val →
      RingMilnor.map (f.denseFieldMap hf.isDominant.denseRange) d a ∈
        stalkCongruence (I.comap f) y.val d) :
    RingMilnor.map (g.denseFieldMap hg.isDominant.denseRange) d a ∈
      stalkCongruence (I.comap g) z.val d := by
  obtain ⟨e, he⟩ := exists_finite_normalization_iso g hg f hf
  have hy : e.hom z.val ∈ closedPoints Y := by
    apply mem_closedPoints_iff.mpr
    simpa only [Set.image_singleton] using e.hom.isClosedMap _ (mem_closedPoints_iff.mp z.property)
  have he' : f (e.hom z.val) = g z.val := congrArg (fun m : Z ⟶ X => m z.val) he
  have hd : DenseRange e.hom := e.hom.surjective.denseRange
  have hmap : (e.hom.denseFieldMap hd).comp (f.denseFieldMap hf.isDominant.denseRange) =
      g.denseFieldMap hg.isDominant.denseRange :=
    (EtaleFundamentalGroups.functionFieldMap_comp_of_dense f hf.isDominant.denseRange
      e.hom hd).trans (Hom.functionFieldMap_congr _ _ he _ _)
  have hm := map_mem_stalkCongruence _ e.hom hd z.val _ (h ⟨_, hy⟩ he')
  rw [← AddMonoidHom.comp_apply, ← RingMilnor.map_comp, hmap,
    ← IdealSheafData.comap_comp, he] at hm
  exact hm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
