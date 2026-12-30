/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveInterior
import Nyll.SchemeTheory.Morphisms.CurveImage
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Finiteness of the extended normalization of an arithmetic curve -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito Scheme.Nisnevich

variable {X T : Scheme.{u}} {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsSeparated q]
    {p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ))}

include q in
theorem extension_isProper {f : T ⟶ U.toScheme} {m : CurveModel T}
    (r : CurveRestriction f m) : IsProper r.extension := by
  cases r with
  | vertical v d j g _ _ =>
    let a : Spec (.of (PrimeField v)) ⟶ Spec (.of (ULift.{u} ℤ)) :=
      (Spec (.of (ULift.{u} ℤ))).fromSpecResidueField v.val
    have : IsClosedImmersion a := isClosed_singleton_iff_isClosedImmersion.mp v.property
    have : IsProper (g ≫ q) := by
      rw [specULiftZIsTerminal.hom_ext (g ≫ q) (d ≫ a)]
      infer_instance
    nyll_kernel_exact IsProper.of_comp g q
  | horizontal K _ g _ _ =>
    have := isFinite_from_integer q K g
    nyll_kernel_exact (inferInstance : IsProper g)

variable (C : ClosedCurve p) {m : CurveModel C.normalized}
    (r : CurveRestriction C.inclusion m)

omit [IsSeparated q] in
theorem extension_nonconstant : ¬ (Set.range r.extension).Subsingleton := by
  intro h
  have hs : (Set.range (C.inclusion ≫ U.ι)).Subsingleton := by
    rw [← r.embedding_extension]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact h (Set.mem_range_self (r.embedding x)) (Set.mem_range_self (r.embedding y))
  have : Subsingleton C.ideal.subscheme := by
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := C.normalize.surjective x
    obtain ⟨b, rfl⟩ := C.normalize.surjective y
    exact C.ideal.subschemeι.isClosedEmbedding.injective (U.ι.isOpenEmbedding.injective
      (hs (Set.mem_range_self a) (Set.mem_range_self b)))
  exact zero_ne_one ((topologicalKrullDim_eq_zero_of_subsingleton
    (Y := C.ideal.subscheme)).symm.trans C.dimension)

include q in
theorem extension_isFinite [LocallyOfFiniteType q] : IsFinite r.extension := by
  have := extension_isProper q r
  have := q.arithmetic_jacobson
  have hd : topologicalKrullDim r.completion = 1 := by
    rw [topologicalKrullDim_eq_height_generic, r.completion_height]
    rfl
  have := r.extension.locallyQuasiFinite_of_nonconstant_curve hd.le
    (extension_nonconstant C r)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
