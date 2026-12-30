/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalization
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.PushforwardStalkDepth

/-! # The rational function of a germ on a finite normalization

A section germ in the direct image stalk has the same image in the
function field on every branch. The resulting map is injective.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ X)
    {x : X} (y : Y) (hy : f y = x)

/-- Evaluate a germ over a point on one branch and pass to rational functions. -/
def branchEvaluation : f.pushforwardStalk x →+* Y.functionField :=
  (algebraMap (Y.presheaf.stalk y) Y.functionField).comp (f.stalkPushforwardOfEq y hy).hom

theorem branchEvaluation_germ {U : X.Opens} (hx : x ∈ U) [Nonempty (f ⁻¹ᵁ U)]
    (a : Γ(Y, f ⁻¹ᵁ U)) :
    branchEvaluation f y hy (f.pushforwardGerm U x hx a) = Y.germToFunctionField _ a := by
  subst x
  refine Eq.trans ?_ (Y.algebraMap_germ_eq_germToFunctionField
    (U := f ⁻¹ᵁ U) (x := y) hx a)
  exact congrArg (algebraMap (Y.presheaf.stalk y) Y.functionField)
    (ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ CommRingCat f.base Y.presheaf U y hx) a)

theorem branchEvaluation_eq (z : Y) (hz : f z = x) :
    branchEvaluation f y hy = branchEvaluation f z hz := by
  ext a
  obtain ⟨U, _, hx, a, rfl⟩ := f.exists_pushforwardGerm_eq (show x ∈ (⊤ : X.Opens) from trivial) a
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, show f y ∈ U from hy.symm ▸ hx⟩⟩
  rw [branchEvaluation_germ, branchEvaluation_germ]

theorem branchEvaluation_injective : Function.Injective (branchEvaluation f y hy) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨U, _, hx, a, rfl⟩ := f.exists_pushforwardGerm_eq (show x ∈ (⊤ : X.Opens) from trivial) a
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, show f y ∈ U from hy.symm ▸ hx⟩⟩
  rw [branchEvaluation_germ] at ha
  have h := Y.germToFunctionField_injective (f ⁻¹ᵁ U)
    (ha.trans (map_zero (Y.germToFunctionField _).hom).symm)
  rw [h]
  exact map_zero (f.pushforwardGerm U x hx).hom

theorem branchEvaluation_algebraMap [IsIntegral X] (hf : DenseRange f)
    (a : X.presheaf.stalk x) :
    branchEvaluation f y hy (algebraMap (X.presheaf.stalk x) (f.pushforwardStalk x) a) =
      f.denseFieldMap hf (algebraMap (X.presheaf.stalk x) X.functionField a) := by
  subst x
  exact (f.functionFieldMap_algebraMap_stalk hf y a).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
