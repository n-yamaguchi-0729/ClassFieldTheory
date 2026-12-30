/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianCurveComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenNorm

/-! # Norm images in henselian class groups

Openness is tested on the normalizations of curves. Once it is known,
density upstairs gives the reverse inclusion on the nose, without
closing either norm subgroup. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- Image of the norm on the henselian classes of the cover. -/
def henselianNormSubgroup (W : FiniteEtale X) : AddSubgroup (HenselianClasses p) :=
  (henselianPush (W.hom ≫ p) p W.hom).range

theorem henselianNorm_le_comap (W : FiniteEtale X) :
    henselianNormSubgroup p W ≤ (normSubgroup p W).comap (henselianInclusion p) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨henselianInclusion _ x, (henselianInclusion_push _ _ _ x).symm⟩

/-- Openness downstairs suffices to descend an actual norm presentation. -/
theorem henselianNorm_eq_comap_of_open (W : FiniteEtale X)
    (ho : IsOpen (henselianNormSubgroup p W : Set (HenselianClasses p))) :
    henselianNormSubgroup p W = (normSubgroup p W).comap (henselianInclusion p) := by
  let U : OpenAddSubgroup (HenselianClasses p) := ⟨henselianNormSubgroup p W, ho⟩
  let V := (henselianOpenEquiv p).symm U
  refine le_antisymm (henselianNorm_le_comap p W) ?_
  rintro a ⟨b, hb⟩
  apply (mem_henselianOpenEquiv_symm p U a).mp
  rw [← hb]
  apply (dense_henselianInclusion (W.hom ≫ p)).induction_on
    (p := fun x => push (W.hom ≫ p) p W.hom x ∈ V) b
  · exact V.isClosed.preimage (continuous_push _ _ _)
  intro x
  rw [← henselianInclusion_push]
  exact (mem_henselianOpenEquiv_symm p U _).mpr ⟨x, rfl⟩

theorem henselianPush_normalization (C : ClosedCurve p) (a : C.model.henselian) :
    henselianPush C.base p C.inclusion ((henselianCurveEquiv C.base C.model).symm a) =
      henselianCurve p C a := by
  apply injective_henselianInclusion p
  rw [henselianInclusion_push, henselianCurveEquiv_symm, ← curveEquiv_symm,
    push_normalization, henselianInclusion_curve]

/-- Lift through a cover of the normalization. This does not require
the ambient scheme to be normal. -/
theorem henselianCurve_norm_mem (W : FiniteEtale X) (C : ClosedCurve p)
    (V : FiniteEtale C.normalized) [IsIntegral V.left] (m : CurveModel V.left)
    (j : V.left ⟶ W.left) [IsFinite j] (hj : j ≫ W.hom = V.hom ≫ C.inclusion)
    (a : m.henselian) :
    henselianCurve p C (m.henselianPush C.model V.hom a) ∈ henselianNormSubgroup p W := by
  let q : V.left ⟶ Spec (.of (ULift.{u} ℤ)) := V.hom ≫ C.base
  let b := (henselianCurveEquiv q m).symm a
  refine ⟨henselianPush q (W.hom ≫ p) j b, ?_⟩
  have he : henselianPush q p (j ≫ W.hom) = henselianPush q p (V.hom ≫ C.inclusion) := by
    simp only [hj]
  rw [henselianPush_comp _ (W.hom ≫ p), henselianPush_comp _ C.base] at he
  have hc := DFunLike.congr_fun he b
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at hc
  rw [hc, ← henselianPush_normalization]
  apply congrArg (henselianPush C.base p C.inclusion)
  apply (henselianCurveEquiv C.base C.model).injective
  rw [ContinuousAddEquiv.apply_symm_apply, henselianCurveEquiv_push q m]
  exact congrArg (m.henselianPush C.model V.hom) ((henselianCurveEquiv q m).apply_symm_apply a)

/-- Reduce the openness of the norm image to the classical curve test.
It suffices to test Galois covers lying over the chosen cover. -/
theorem isOpen_henselianNorm_of_curves [ConnectedSpace X] (W : FiniteEtale X)
    [ConnectedSpace W.left]
    (h : ∀ (C : ClosedCurve p) (V : FiniteEtale C.normalized)
      [IsGalois V] [IsIntegral V.left] (m : CurveModel V.left),
        IsOpen (Set.range (m.henselianPush C.model V.hom))) :
    IsOpen (henselianNormSubgroup p W : Set (HenselianClasses p)) := by
  apply (Presentation.isOpen_subgroup_iff (henselianBranch p) (centre p)
    (henselianNormSubgroup p W)).mpr
  intro C
  obtain ⟨V, _, j, _, hj⟩ := exists_galois_lift_of_finite C.inclusion W
  have := connectedSpace_left_of_isConnected V
  have := C.model.normal
  obtain ⟨_, _⟩ := normal_cover V
  let f : V.left ⟶ C.normalized := V.hom
  have : IsFiniteEtale f := V.prop
  have : Surjective f := IsFiniteEtale.surjective f
  obtain ⟨m⟩ := exists_curveModel (f ≫ C.base)
    ((topologicalKrullDim_eq_of_isIntegralHom_of_surjective f).trans C.model.dimension)
  apply AddSubgroup.isOpen_mono (H₁ := (m.henselianPush C.model V.hom).toAddMonoidHom.range)
    (H₂ := (henselianNormSubgroup p W).comap (henselianCurve p C)) _ (h C V m)
  rintro _ ⟨a, rfl⟩
  exact henselianCurve_norm_mem p W C V m j hj a

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
