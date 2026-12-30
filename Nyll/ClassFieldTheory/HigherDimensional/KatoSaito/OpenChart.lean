/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenRepresentatives
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ModulusOrder
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafResolution

/-! # Affine charts with specified generic field and modulus -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open EtaleFundamentalGroups TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]

local notation "R" => X.presheaf.obj (op U)
local notation "f" => IsAffineOpen.fromSpec hU

variable {K : Type u} [Field K] (p : Spec (.of K) ⟶ X) [IsDominant p] [IsPreimmersion p]

omit [IsIntegral X] [Nonempty U] in
theorem comap_chart (I : X.IdealSheafData) :
    I.comap f = specIdealSheafOrderIso R (I.ideal ⟨U, hU⟩) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen I f ⟨U, hU⟩ _
    hU.fromSpec_preimage_self.ge, specIdealSheafOrderIso_apply, ideal_specIdealSheaf_top]
  have he : (f).appLE U ⊤ hU.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso R).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    rw [Subsingleton.elim ((eqToHom hU.fromSpec_preimage_self).op ≫
      (homOfLE hU.fromSpec_preimage_self.ge).op) (𝟙 _), (Spec R).presheaf.map_id, Category.comp_id]
  rw [he]
  rfl

/-- Coordinates on this open inside the specified generic field. -/
abbrev chartAlgebra : Algebra R K :=
  ((genericFieldSourceRingEquiv p).toRingHom.comp (X.germToFunctionField U).hom).toAlgebra

include hU in
theorem chart_fraction :
    let _ := chartAlgebra (U := U) p
    IsFractionRing R K := by
  let _ := chartAlgebra (U := U) p
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  exact IsFractionRing.of_algEquiv
    (AlgEquiv.ofCommutes (e := genericFieldSourceRingEquiv p) (fun _ => rfl))

theorem chart_map :
    let _ := chartAlgebra (U := U) p
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ f = p := by
  let _ := chartAlgebra (U := U) p
  let e : X.functionField ⟶ CommRingCat.of K := CommRingCat.ofHom
    (genericFieldSourceRingEquiv p).toRingHom
  change Spec.map (X.germToFunctionField U ≫ e) ≫ f = p
  rw [Spec.map_comp, Category.assoc]
  have hx : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using (inferInstance : Nonempty U))
  exact (congrArg (fun a => Spec.map e ≫ a) (hU.fromSpecStalk_eq_fromSpecStalk hx)).trans
    (genericFieldSourceIso_hom_fromSpecStalk p)

theorem chart_tower (x : U) :
    let _ := chartAlgebra (U := U) p
    let _ := genericFieldSourceStalkAlgebra p x.val
    IsScalarTower R (X.presheaf.stalk x.val) K := by
  let _ := chartAlgebra (U := U) p
  let _ := genericFieldSourceStalkAlgebra p x.val
  apply IsScalarTower.of_algebraMap_eq'
  exact RingHom.ext fun a => congrArg (genericFieldSourceRingEquiv p)
    (IsScalarTower.algebraMap_apply R (X.presheaf.stalk x.val) X.functionField a)

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
