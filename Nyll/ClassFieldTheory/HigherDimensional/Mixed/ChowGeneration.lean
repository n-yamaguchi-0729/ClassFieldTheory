/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalChow
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.KatoSaito
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameGeometric
public import Nyll.SchemeTheory.Cycles.Zero.IntegerGeneration

/-! # Kerz–Schmidt 9.1, finite generation of zero-cycles over the integers -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

/-- Tame reciprocity gives finite generation before passing to Chow groups. -/
theorem tameClasses_fg {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    [IsIntegral X] (c : X ⟶ Spec (.of k)) [Smooth c] [QuasiCompact c] [IsSeparated c] :
    Module.Finite ℤ (TameClasses c) := by
  let z := X.algClosedPointHom (Classical.arbitrary X)
  let f := (tameDegree c).toIntLinearMap
  have : Finite f.ker := (tame_correspondence c z).sequence.finite
  apply Module.Finite.of_exact (f := f.ker.subtype) (g := f.rangeRestrict) _
    (fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩)
  intro a
  constructor
  · intro ha
    exact ⟨⟨a, congrArg Subtype.val ha⟩, rfl⟩
  · rintro ⟨⟨b, hb⟩, rfl⟩
    exact Subtype.ext hb

namespace Mixed

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- The dense open is allowed to depend on the characteristic of
the generic point. No regularity of the complement is assumed. -/
theorem exists_fg_open [IsIntegral X] :
    ∃ U : X.Opens, Nonempty U.toScheme ∧ Module.Finite ℤ (IntegerChowZero (U.ι ≫ p)) := by
  by_cases hc : IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))
  · obtain ⟨k, _, _, c, he⟩ := p.exists_vertical_structure hc
    let g := specULiftZIsTerminal.from (Spec (.of k))
    have : IsSeparated (c ≫ g) := he.symm ▸ (inferInstance : IsSeparated p)
    have : QuasiCompact (c ≫ g) := he.symm ▸ (inferInstance : QuasiCompact p)
    have : LocallyOfFiniteType (c ≫ g) := he.symm ▸ (inferInstance : LocallyOfFiniteType p)
    have := IsSeparated.of_comp c g
    have := QuasiCompact.of_comp c g
    have := locallyOfFiniteType_of_comp c g
    obtain ⟨U, hu, hx, h⟩ := exists_isAffineOpen_mem_and_subset
      (c.genericPoint_mem_smoothLocus_of_perfectField (K := k))
    have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
    have : IsAffine U.toScheme := hu
    have := isIntegral_of_isOpenImmersion U.ι
    have : QuasiCompact U.ι := QuasiCompact.of_comp U.ι p
    have : Smooth (U.ι ≫ c) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      exact top_unique fun x _ => h x.property
    have := tameClasses_fg (U.ι ≫ c)
    exact ⟨U, inferInstance, Module.Finite.of_surjective
      (tameToChow (U.ι ≫ p) (U.ι ≫ c)).toIntLinearMap (tameToChow_surjective _ _)⟩
  · have := dominant_of_nonclosed_integer_image p _ hc
    obtain ⟨U, hx, hu, _⟩ := p.exists_smooth_arithmetic_open
    have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
    have : IsAffine U.toScheme := hu
    have := isIntegral_of_isOpenImmersion U.ι
    have : QuasiCompact U.ι := QuasiCompact.of_comp U.ι p
    have := U.ι.isDominant_of_isOpenImmersion
    have := finite_integerChowZero (U.ι ≫ p)
      (isRegular_of_smooth (U.ι ≫ p) inferInstance isRegular_spec_uliftInt)
    exact ⟨U, inferInstance, inferInstance⟩

/-- **Kerz–Schmidt, Theorem 9.1**, first assertion. This works for every
separated scheme of finite type over the integers. -/
theorem integerChowZero_fg : Module.Finite ℤ (IntegerChowZero p) := by
  apply IntegerChowZero.fg_of_dense_opens
  intro Y _ i _
  exact exists_fg_open (i ≫ p)

end Mixed

end HigherDimensionalClassFieldTheory.Wiesend
