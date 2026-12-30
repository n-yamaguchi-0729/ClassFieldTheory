/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.InertiaBound
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.IndividualOrder
import Mathlib.Data.Nat.Factorization.Basic

/-! # From tame inertia to a uniform invertible exponent -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale
open TopologicalSpace EtaleFundamentalGroups.Inertia

namespace SplittingRule

attribute [local instance] isDominant_fromSpecStalk_genericPoint
  Scheme.Hom.isDominant_of_isOpenImmersion

variable {X Y C T : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral C] [IsIntegral T]
    {D : SplittingRule X} {j : X ⟶ C} [IsOpenImmersion j] {B : ℕ}

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "pX" => X.fromSpecStalk (genericPoint X)
local notation "ηX" => (ξ F Ω ≫ pX)

open EtaleFundamentalGroups.Tame

/-- The prime-to-characteristic part of the factorial works, even if
the order of the quotient itself is divisible by the characteristic. -/
theorem Fits.inertiaBound_of_tame [IsNormalIntegral X] {k : Type u} [Field k] [Finite k]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    {N : OpenNormalSubgroup π₁ᵉᵗ(ηX)} (hN : D.Fits N) (hB : N.toSubgroup.index ≤ B)
    (hw : ∀ (x : closedPoints C), x.val ∉ Set.range j →
      (absoluteNormalizationWildImageAt k F Ω c j pX x.val (mem_closedPoints_iff.mp x.property)).map
        (fieldSourceAbsoluteGaloisHom F Ω pX).toMonoidHom ≤ N.toSubgroup) :
    D.InertiaBound j B (ordCompl[ringChar k] B.factorial) := by
  refine ⟨N, hN, hB, ?_⟩
  intro x σ hσ
  by_cases hx : x.val ∈ Set.range j
  · have hu : sourceAbsoluteStalkInertiaImage (pX ≫ j) Ω x.val ≤
        (fieldSourceAbsoluteGaloisHom F Ω pX).toMonoidHom.ker := by
      obtain ⟨y, hy⟩ := hx
      rw [← hy]
      exact sourceAbsoluteStalkInertiaImage_open_le_ker pX Ω j y
    have h1 : fieldSourceAbsoluteGaloisHom F Ω pX σ = 1 :=
      (sourceInertia_le_iff _ _ _).mp hu σ hσ
    rw [h1, one_pow]
    exact N.one_mem
  let χ := (quotientProj N).comp (fieldSourceAbsoluteGaloisHom F Ω pX)
  have hc : ¬ringChar k ∣ orderOf (χ σ) :=
    not_dvd_orderOf_of_absoluteWild k F Ω c j pX x.val (mem_closedPoints_iff.mp x.property)
      χ (fun _ ht => quotientProj_eq_one_iff.mpr (hw x hx (Subgroup.mem_map_of_mem _ ht))) σ hσ
  have hd : orderOf (χ σ) ∣ N.toSubgroup.index := by
    rw [Subgroup.index_eq_card]
    exact orderOf_dvd_natCard _
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  apply quotientProj_eq_one_iff.mp
  rw [map_pow]
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_ordCompl_of_dvd_not_dvd (hd.trans (Nat.dvd_factorial Subgroup.index_pos hB)) hc)

/-- A quotient already defined on the completion has trivial inertia. -/
theorem Fits.inertiaBound_on_open [IsNormalIntegral C] (P : SplittingRule C)
    {N : OpenNormalSubgroup π₁ᵉᵗ(ηX ≫ j)} (hN : P.Fits N)
    (hB : N.toSubgroup.index ≤ B) (n : ℕ) : (P.pull j).InertiaBound j B n := by
  refine ⟨_, hN.pull j ηX (Iso.refl _), (index_coverSubgroup_le _ j ηX _).trans hB, ?_⟩
  intro x σ hσ
  have hu : fieldSourceAbsoluteGaloisHom F Ω (pX ≫ j) σ = 1 :=
    (sourceInertia_le_iff _ _ _).mp (sourceAbsoluteStalkInertiaImage_le_ker
      (pX ≫ j) Ω x.val) σ hσ
  have he := fieldSourceAbsoluteGaloisHom_naturality F F Ω j pX (pX ≫ j)
    (Category.assoc _ _ _) σ
  have hs : fundamentalGroupHom j ηX (fieldSourceAbsoluteGaloisHom F Ω pX σ) = 1 :=
    (continuousConjAut (eqToIso (congrArg fiber (Category.assoc (ξ F Ω) pX j)))).injective
      (he.trans (hu.trans (map_one _).symm))
  change (Iso.refl _).conjAut (fundamentalGroupHom j ηX
    (fieldSourceAbsoluteGaloisHom F Ω pX σ ^ n)) ∈ N
  rw [map_pow, hs, one_pow, map_one]
  exact N.one_mem

end SplittingRule

end AlgebraicGeometry.FiniteEtale
