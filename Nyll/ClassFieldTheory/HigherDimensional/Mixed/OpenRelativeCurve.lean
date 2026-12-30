/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenHorizontal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameFiniteness
import Nyll.SchemeTheory.Morphisms.ConstantCurveExtension

/-! # The arithmetic open image theorems for tame quotients -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X Y R : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : Y ⟶ X) [LocallyOfFiniteType i] [LocallyQuasiFinite i] [QuasiCompact i]
    (g : X ⟶ R) (hR : HasNumberModel R)
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of L) ⟶ Y)

include hR in
theorem isOpen_range_relativeAbelianMap
    (ho : IsOpen (Set.range (abelianFundamentalGroupHom y i z))) :
    IsOpen (Set.range (relativeAbelianMap q p i g y z hR)) := by
  let K := wildMonodromy p g z
  let t := QuotientAddGroup.mk' K
  let u := (abelianFundamentalGroupHom y i z).toMonoidHom.toAdditive
  have he : Set.range (relativeAbelianMap q p i g y z hR) = t '' (Set.range u) := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (wildMonodromy q (i ≫ g) y) a
      exact ⟨_, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨QuotientAddGroup.mk a, rfl⟩
  rw [he]
  exact (show IsOpenMap t from QuotientAddGroup.isOpenMap_coe) _ ho

variable [IsNormal X] [IsDominant p]

/-- **Kerz–Schmidt 2.9(ii)** in mixed characteristic. Every
curve has open image after tame abelianization. -/
theorem isOpen_range_tameAbelianMap :
    IsOpen (Set.range (relativeAbelianMap q p i p y z hasNumberModel_integer)) := by
  have := finite_tameAbelian_of_dominant p z
  have := isClosed_wildMonodromy p p z
  exact isOpen_discrete _

include hR in
/-- **Kerz–Schmidt 2.9(iii)** in mixed characteristic. In fact the
chosen curve already has open image before passing to relative tame quotients. -/
theorem exists_open_relative_horizontal :
    ∃ C : ClosedCurve p, IsDominant (C.inclusion ≫ g) ∧
      IsOpen (Set.range (relativeAbelianMap C.base p C.inclusion g C.model.generic z hR)) := by
  obtain ⟨C, hC, ho⟩ := exists_open_horizontal p z
  refine ⟨C, ?_, isOpen_range_relativeAbelianMap p C.base C.inclusion g hR z C.model.generic ho⟩
  obtain ⟨F, _, _, j, _⟩ := hR
  let a := C.inclusion ≫ g
  have : Nonempty R := ⟨a (genericPoint C.normalized)⟩
  have := isIntegral_of_isOpenImmersion j
  apply a.isDominant_of_nonconstant_to_curve (CurveModel.dimension_numberRing_open F j).le
  intro h
  have := C.model.jacobson
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C.normalized))
    isClosed_univ.isLocallyClosed
  have := Scheme.Hom.arithmetic_jacobson (𝟙 (Spec (.of (ULift.{u} ℤ))))
  let r := specULiftZIsTerminal.from R
  have he : C.base (genericPoint C.normalized) = C.base x := by
    rw [specULiftZIsTerminal.hom_ext C.base (a ≫ r)]
    exact congrArg r (h (Set.mem_range_self _) (Set.mem_range_self _))
  apply C.base.arithmetic_generic_nonclosed
  rw [he]
  exact C.base.closedPoints_subset_preimage_closedPoints hx

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
