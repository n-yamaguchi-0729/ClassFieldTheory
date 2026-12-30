/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerOpen
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ProjectiveCurveFactorization

/-! # Completing a horizontal curve in a proper arithmetic scheme

The omitted primes of a number ring carry discrete valuation stalks, so
properness extends the map across them. Finiteness over the given open
then forces the square with that open to be cartesian.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X T : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    (K : Type u) [Field K] [NumberField K]
    [IsIntegral T] (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "D" => Spec (CommRingCat.of (𝓞 K))

/-- Every point missing on an integral open of a number ring is nonzero. -/
theorem missing_ne_bot (x : PrimeSpectrum (𝓞 K)) (hx : x ∉ Set.range j) :
    x.asIdeal ≠ ⊥ := by
  intro h
  apply hx
  apply Arithmetic.range_generic_subset K j
  refine ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext ?_⟩
  rw [h]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (𝓞 K) K)

/-- The scheme-theoretic compactification adds only finitely many points. -/
theorem finite_integer_boundary : ((j.opensRange : Set D)ᶜ).Finite := by
  have h := (Arithmetic.finite_missing_places K j).image
    fun v => (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K))
  exact h.subset fun x hx => ⟨⟨x.asIdeal, x.isPrime, missing_ne_bot K j x hx⟩, hx, rfl⟩

/-- The local ring at an omitted prime of the arithmetic curve is a DVR. -/
theorem isDiscreteValuationRing_missing (x : D) (hx : x ∉ Set.range j) :
    IsDiscreteValuationRing ((D).presheaf.stalk x) := by
  let : Algebra (𝓞 K) ((D).presheaf.stalk x) := StructureSheaf.stalkAlgebra (𝓞 K) x
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsLocalization.AtPrime ((D).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (𝓞 K) x
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (𝓞 K) (missing_ne_bot K j x hx) ((D).presheaf.stalk x)

include p in
/-- Properness gives a unique extension from a nonempty open of a number ring. -/
theorem existsUnique_extend_from_integer_open [IsProper p] (m : T ⟶ X) :
    ∃! g : D ⟶ X, j ≫ g = m := by
  let d := specULiftZIsTerminal.from D
  have hd : Dense (j.opensRange : Set D) :=
    j.opensRange.isOpen.dense (Set.range_nonempty j)
  obtain ⟨g, _, h⟩ := exists_extension_of_finite_compl_valuationRing_stalk d p j.opensRange hd
    (finite_integer_boundary K j) (fun x hx => by
      have := isDiscreteValuationRing_missing K j x hx
      exact ⟨inferInstance, inferInstance⟩) (j.isoOpensRange.inv ≫ m)
    (specULiftZIsTerminal.hom_ext _ _)
  have hg : j ≫ g = m := by
    rw [← Scheme.Hom.isoOpensRange_hom_ι j, Category.assoc, h, Iso.hom_inv_id_assoc]
  have : IsDominant j := ⟨hd⟩
  exact ⟨g, hg, fun _ hc => ext_of_isDominant_of_isSeparated p
    (specULiftZIsTerminal.hom_ext _ _) j (hc.trans hg.symm)⟩

include p in
/-- A whole arithmetic curve is finite over a separated arithmetic scheme. -/
theorem isFinite_from_integer [IsSeparated p] (g : D ⟶ X) : IsFinite g := by
  let a := Spec.preimage (g ≫ p)
  have hfin : a.hom.Finite := by
    apply RingHom.Finite.of_comp_finite (f := algebraMap ℤ (ULift.{u} ℤ))
    rw [Subsingleton.elim (a.hom.comp _) (algebraMap ℤ (𝓞 K))]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have he : Spec.map a = g ≫ p := Spec.map_preimage _
  have : IsFinite (g ≫ p) := he ▸ (IsFinite.SpecMap_iff a).2 hfin
  exact IsFinite.of_comp g p

omit [IsIntegral T] in
/-- A separated extension of a finite map from a dense open acquires
no extra points above the target open. -/
theorem preimage_eq_of_finite_dense_open {C : Scheme.{u}} (U : X.Opens)
    (i : T ⟶ C) [IsOpenImmersion i] [IsDominant i] (f : T ⟶ U.toScheme) [IsFinite f]
    (g : C ⟶ X) [IsSeparated g] (h : i ≫ g = f ≫ U.ι) :
    g ⁻¹ᵁ U = i.opensRange := by
  let c : T ⟶ pullback g U.ι := pullback.lift i f h
  have hc : c ≫ pullback.fst g U.ι = i := pullback.lift_fst _ _ _
  have hf : c ≫ pullback.snd g U.ι = f := pullback.lift_snd _ _ _
  have : IsOpenImmersion (c ≫ pullback.fst g U.ι) := hc.symm ▸ inferInstance
  have : IsOpenImmersion c := IsOpenImmersion.of_comp c (pullback.fst g U.ι)
  have : IsFinite (c ≫ pullback.snd g U.ι) := hf.symm ▸ inferInstance
  have : IsFinite c := IsFinite.of_comp c (pullback.snd g U.ι)
  have : IsDominant (c ≫ pullback.fst g U.ι) := hc.symm ▸ inferInstance
  have : IsDominant c := IsDominant.of_comp_of_isOpenImmersion c (pullback.fst g U.ι)
  have : IsIso c := (isIso_iff_isOpenImmersion_and_surjective c).mpr
    ⟨inferInstance, inferInstance⟩
  have he := (Scheme.Hom.opensRange_comp_of_isIso c (pullback.fst g U.ι)).symm
  rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι] at he
  simpa only [hc] using he

variable (U : X.Opens) (f : T ⟶ U.toScheme) [IsFinite f]

omit [NumberField K]

/-- The compactified curve restricts to the given finite curve over the open. -/
theorem horizontalCompactification_preimage (g : D ⟶ X) (h : j ≫ g = f ≫ U.ι) :
    g ⁻¹ᵁ U = j.opensRange := by
  have : IsDominant j := ⟨j.opensRange.isOpen.dense (Set.range_nonempty j)⟩
  exact preimage_eq_of_finite_dense_open U j f g h

/-- The square over the open is cartesian for any extension. -/
theorem horizontalCompactification_isPullback (g : D ⟶ X) (h : j ≫ g = f ≫ U.ι) :
    IsPullback j f g U.ι := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ h
  rw [Scheme.Opens.opensRange_ι]
  exact horizontalCompactification_preimage K j U f g h

include p in
/-- A finite horizontal curve in an open of a proper arithmetic scheme extends
uniquely to the spectrum of its ring of integers with exactly that inverse image. -/
theorem existsUnique_horizontalCompactification [IsProper p] (V : X.Opens)
    (L : Type u) [Field L] [NumberField L] {S : Scheme.{u}} [IsIntegral S]
    (i : S ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i] (m : S ⟶ V.toScheme) [IsFinite m] :
    ∃! g : Spec (.of (𝓞 L)) ⟶ X, i ≫ g = m ≫ V.ι ∧ g ⁻¹ᵁ V = i.opensRange := by
  obtain ⟨g, hg, hu⟩ := existsUnique_extend_from_integer_open p L i (m ≫ V.ι)
  exact ⟨g, ⟨hg, horizontalCompactification_preimage L i V m g hg⟩, fun a ha => hu a ha.1⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
