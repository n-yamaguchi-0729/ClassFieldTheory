/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.AbelianDatum
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.InertTests
import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralPoint

/-! # An abelian covering datum has only abelian realizations -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open ProCGroups.ProC.OpenNormalSubgroup

variable [IsIntegral X]

include p in
omit [QuasiCompact p] [IsSeparated p] in
/-- A regular affine open containing the generic point, in either characteristic. -/
theorem exists_regular_affine_open :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ IsAffineOpen U ∧ IsRegular U.toScheme := by
  let V : X.Opens := ⟨regularLocus X, p.arithmetic_regularLocus⟩
  have hg : genericPoint X ∈ V := by
    change IsRegularLocalRing (X.presheaf.stalk (genericPoint X))
    let : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
    infer_instance
  obtain ⟨U, ha, hu, he⟩ := exists_isAffineOpen_mem_and_subset hg
  refine ⟨U, hu, ha, (U.ι ≫ p).arithmetic_regular_iff.mpr ?_⟩
  intro y
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι y.val).mpr (he y.val.property)

namespace AbelianDatum

variable {z : Spec (.of Ω) ⟶ X} {N : OpenNormalSubgroup π₁ᵉᵗ(z)}

omit [IsIntegral X] [IsSepClosed Ω] [IsSepClosed L] in
theorem abelian_of_surjective [IsIntegral Y] (i : Y ⟶ X) (w : Spec (.of L) ⟶ Y)
    (s : fiber (w ≫ i) ≅ fiber z)
    (hs : Function.Surjective (pullbackQuotient (quotientProj N) i w s))
    (ha : IsMulCommutative (π₁ᵉᵗ(w) ⧸ (coverSubgroup N i w s).toSubgroup)) :
    IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup) := by
  let f := pullbackQuotient (quotientProj N) i w s
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  change f x * f y = f y * f x
  rw [← map_mul, ← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact quotientProj_eq_one_iff.mpr (abelian_quotient_iff.mp ha x y)

variable (h : AbelianDatum p D) (hn : D.Fits N)

include h hn in
theorem abelian_affine [IsAffine X] (hX : IsRegular X) :
    IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup) := by
  by_cases hd : 0 < topologicalKrullDim X
  · obtain ⟨_, _, ht⟩ := exists_inert_tests p hX (quotientProj N) (quotientProj_surjective N) hd
    obtain ⟨_, C, _, _, hi⟩ := ht ∅ Set.finite_empty (Set.empty_subset _) 1 Nat.one_pos
    let w := C.model.generic
    let s := (nonempty_fiber_iso (w ≫ C.inclusion) z).some
    apply abelian_of_surjective C.inclusion w s (hi w s)
    have he := SplittingRule.Fits.unique (SplittingRule.Fits.pull hn C.inclusion w s)
      (dense_fieldFrobeniusElements_normal C.base w) (h.fits_curve C)
    exact abelian_quotient_mono he.ge (h.comm C)
  have : Subsingleton X := X.subsingleton_of_topologicalKrullDim_le_zero (le_of_not_gt hd)
  let x : closedPoints X := ⟨genericPoint X, isClosed_singleton⟩
  have := p.arithmetic_finite_residueField x
  let i := X.fromSpecResidueField x.val
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp x.property
  have : Surjective i := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective i
  have := p.arithmetic_locallyNoetherian
  have := isNormal_of_isRegular X hX
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  let w := ξ₀ (X.residueField x.val)
  let s := (nonempty_fiber_iso (w ≫ i) z).some
  have := cyclic_point_quotient (E := X.residueField x.val) (coverSubgroup N i w s)
  exact abelian_of_surjective i w s ((quotientProj_surjective N).comp
    (s.conjAut.surjective.comp (fundamentalGroupHom_surjective_of_isOpenImmersion i w)))
    inferInstance

include h hn in
/-- Kerz–Schmidt Remark 3.2, also on normal schemes with singular points. -/
theorem abelian_realization [IsNormal X] :
    IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup) := by
  obtain ⟨U, hu, ha, hr⟩ := exists_regular_affine_open (p := p)
  have : Nonempty U.toScheme := ⟨⟨_, hu⟩⟩
  have : IsAffine U.toScheme := ha
  have := p.arithmetic_noetherian
  have := isIntegral_of_isOpenImmersion U.ι
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  let y := U.toScheme.algClosedPointHom ⟨_, hu⟩
  let s := (nonempty_fiber_iso (y ≫ U.ι) z).some
  exact abelian_of_surjective U.ι y s ((quotientProj_surjective N).comp
    (s.conjAut.surjective.comp (fundamentalGroupHom_surjective_of_isOpenImmersion U.ι y)))
    ((h.pull (U.ι ≫ p) U.ι).abelian_affine (SplittingRule.Fits.pull hn U.ι y s) hr)

end AbelianDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
