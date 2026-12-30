/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.NumberRingModel
public import Nyll.SchemeTheory.Morphisms.CurveQuasiFinite
public import Nyll.SchemeTheory.Sheaves.IdealSheafDataReducedSubschemeVanishingIdealLeKer
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Examples
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # The vertical and horizontal alternatives for arithmetic curves -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

open scoped NumberField

/-- A reduced scheme mapping into a closed point factors through the
point with its reduced structure. -/
theorem Scheme.Hom.exists_factor_residue_of_closed_generic {T Y : Scheme.{u}} [IsIntegral T]
    (f : T ⟶ Y) (hc : IsClosed ({f (genericPoint T)} : Set Y)) :
    ∃ i : T ⟶ Spec (.of (Y.residueField (f (genericPoint T)))),
      i ≫ Y.fromSpecResidueField (f (genericPoint T)) = f := by
  let y := f (genericPoint T)
  let g := Y.fromSpecResidueField y
  have : IsClosedImmersion g := isClosed_singleton_iff_isClosedImmersion.mp hc
  have hl : g.ker ≤ f.ker := by
    apply Scheme.IdealSheafData.le_ker_of_range_subset_support
    apply Set.Subset.trans _ g.range_subset_ker_support
    rw [Scheme.range_fromSpecResidueField]
    rintro _ ⟨x, rfl⟩
    exact ((genericPoint_specializes x).map f.continuous).mem_closed hc rfl
  exact ⟨IsClosedImmersion.lift g f hl, IsClosedImmersion.lift_fac g f hl⟩

variable [IsIntegral X]

omit [LocallyOfFiniteType p] in
/-- A vertical integral scheme admits an actual structure morphism
over a finite field. -/
theorem Scheme.Hom.exists_vertical_structure
    (hc : IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (c : X ⟶ Spec (.of k)),
      c ≫ specULiftZIsTerminal.from _ = p := by
  let S := Spec (.of (ULift.{u} ℤ))
  let y := p (genericPoint X)
  obtain ⟨c, _⟩ := p.exists_factor_residue_of_closed_generic hc
  have ht := Scheme.Hom.arithmetic_finite_residueField (𝟙 S) ⟨y, hc⟩
  exact ⟨S.residueField y, inferInstance, ht, c, specULiftZIsTerminal.hom_ext _ _⟩

/-- A horizontal normal separated integral arithmetic curve is an open
of the spectrum of the full ring of integers of a number field. -/
theorem Scheme.Hom.exists_horizontal_open [QuasiCompact p] [IsSeparated p] [IsNormal X]
    (hd : topologicalKrullDim X ≤ 1)
    (hn : ¬ IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (j : X ⟶ Spec (.of (𝓞 K))),
      IsOpenImmersion j := by
  let S := Spec (.of (ULift.{u} ℤ))
  have hnS := isNagataScheme_of_locallyOfFiniteType_over_uliftInt (𝟙 S)
  have := isNoetherianRing_uliftInt.{u}
  have := jacobsonSpace_spec_uliftInt.{u}
  have := p.arithmetic_noetherian
  have := locallyQuasiFinite_of_dim_le_one p hd hn
  have : IsNormal p.normalization := isNormal_normalization p
    (Stacks.AlgebraicGeometry.Normalization.finite_irreducibleComponents_of_isNagataScheme _
      (isNagataScheme_of_locallyOfFiniteType_over_uliftInt p))
  have : IsFinite p.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType p hnS
  have he : ¬ IsClosed ({p.fromNormalization (p.toNormalization (genericPoint X))} : Set S) := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact hn
  obtain ⟨K, hK, hN, ⟨e⟩⟩ := exists_numberRing_iso p.fromNormalization _ he
  exact ⟨K, hK, hN, p.toNormalization ≫ e.hom, inferInstance⟩

end AlgebraicGeometry
