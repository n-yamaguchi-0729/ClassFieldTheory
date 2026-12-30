/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNorm

/-! # Openness of arithmetic norm subgroups -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

theorem push_normalization (C : ClosedCurve p) (a : C.model.Group) :
    push C.base p C.inclusion ((curveEquiv C.base C.model).symm a) = fromCurve p C a := by
  rw [curveEquiv_symm, push_fromTest]
  simp only [Category.id_comp, fromTest_inclusion]

/-- The curve norm maps into the full norm whenever the cover of
the normalization maps to the given cover of the ambient scheme. -/
theorem norm_le_comap (W : FiniteEtale X) (C : ClosedCurve p) (V : FiniteEtale C.normalized)
    (j : V.left ⟶ W.left) [IsFinite j] (hj : j ≫ W.hom = V.hom ≫ C.inclusion) :
    normSubgroup C.base V ≤ (normSubgroup p W).comap (push C.base p C.inclusion) := by
  rintro _ ⟨b, rfl⟩
  refine ⟨push (V.hom ≫ C.base) (W.hom ≫ p) j b, ?_⟩
  have he : push (V.hom ≫ C.base) p (j ≫ W.hom) =
      push (V.hom ≫ C.base) p (V.hom ≫ C.inclusion) := by simp only [hj]
  rw [push_comp _ (W.hom ≫ p), push_comp _ C.base] at he
  exact DFunLike.congr_fun he b

/-- Openness needs neither regularity nor flatness of the base. -/
theorem isOpen_normSubgroup [ConnectedSpace X] (W : FiniteEtale X) [ConnectedSpace W.left] :
    IsOpen (normSubgroup p W : Set (Classes p)) := by
  apply (isOpen_subgroup_iff p _).mpr
  intro C
  obtain ⟨V, _, j, _, hj⟩ := exists_galois_lift_of_finite C.inclusion W
  have := connectedSpace_left_of_isConnected V
  let e := (curveEquiv C.base C.model).symm
  let H := (normSubgroup C.base V).comap e.toAddEquiv.toAddMonoidHom
  have hH : IsOpen (H : Set C.model.Group) :=
    (isOpen_curve_norm C.base V C.model).preimage e.continuous
  apply AddSubgroup.isOpen_mono (H₁ := H)
    (H₂ := (normSubgroup p W).comap (fromCurve p C)) _ hH
  intro a ha
  change fromCurve p C a ∈ normSubgroup p W
  rw [← push_normalization]
  exact norm_le_comap p W C V j hj ha

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
