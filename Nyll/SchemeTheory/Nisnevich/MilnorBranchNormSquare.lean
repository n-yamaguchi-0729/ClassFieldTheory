/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNormStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalization
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

/-! # Norm compatibility with a commutative square of birational models -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

variable {W Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral W] [IsIntegral Z]
    (i : Y ⟶ X) (j : Z ⟶ W) (f : W ⟶ X) (g : Z ⟶ Y)
    (e : g ≫ i = j ≫ f)

include e in
theorem denseFieldMap_square (hi : DenseRange i) (hj : DenseRange j)
    (hf : DenseRange f) (hg : DenseRange g) :
    (g.denseFieldMap hg).comp (i.denseFieldMap hi) =
      (j.denseFieldMap hj).comp (f.denseFieldMap hf) := by
  refine (EtaleFundamentalGroups.functionFieldMap_comp_of_dense i hi g hg).trans ?_
  refine Eq.trans ?_ (EtaleFundamentalGroups.functionFieldMap_comp_of_dense f hf j hj).symm
  exact Scheme.Hom.functionFieldMap_congr _ _ e _ _

include e in
theorem denseFieldNorm_birational (hi : IsBirational i) (hj : IsBirational j)
    (hf : DenseRange f) (hg : DenseRange g) (a : W.functionFieldˣ) :
    denseFieldNorm g hg (Units.map (j.denseFieldMap hj.isDominant.denseRange).toMonoidHom a) =
      Units.map (i.denseFieldMap hi.isDominant.denseRange).toMonoidHom (denseFieldNorm f hf a) := by
  let := (f.denseFieldMap hf).toAlgebra
  let := (g.denseFieldMap hg).toAlgebra
  let E := RingEquiv.ofBijective (i.denseFieldMap hi.isDominant.denseRange)
    (denseFieldMap_bijective_of_birational i _ hi)
  let F := RingEquiv.ofBijective (j.denseFieldMap hj.isDominant.denseRange)
    (denseFieldMap_bijective_of_birational j _ hj)
  have he : RingHom.comp (algebraMap Y.functionField Z.functionField) E.toRingHom =
      RingHom.comp F.toRingHom (algebraMap X.functionField W.functionField) :=
    denseFieldMap_square i j f g e hi.isDominant.denseRange hj.isDominant.denseRange hf hg
  apply Units.ext
  exact ((congrArg E (Algebra.norm_eq_of_equiv_equiv E F he (a : W.functionField))).trans
    (E.apply_symm_apply _)).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
