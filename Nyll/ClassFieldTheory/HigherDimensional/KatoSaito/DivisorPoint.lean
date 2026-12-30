/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ScalarSymbols
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorSupport
public import Nyll.SchemeTheory.Nisnevich.CurveRelative

/-! # Comparing the divisor and coniveau boundaries with their signs

The divisor need only be given by a scalar at one point and vanish
elsewhere. We split its difference from a global principal divisor off
on a complementary finite set.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open AlgebraicGeometry AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}}

open EtaleFundamentalGroups

variable [IsIntegral X] {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    [IsDominant p] [IsPreimmersion p]

open MilnorSupport

variable (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

variable [NoetherianSpace X] (hd : height (genericPoint X) = 1)
    [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    (x : closedPoints X) (a : Additive Kˣ) (D : globalDivisors p I)

local notation "M" => relativeMilnor I 1
local notation "F" => divisorSheaf p I
local notation "P" => scalarDivisor p I (baseObject X)
local notation "t" => testToBase (⊤ : X.Opens)
local notation "j" R:max => testMap (le_top : punctured R ≤ ⊤)

variable (hs : ∀ y : X, y ≠ x.val → AgreeAtPoint (divisorSheaf p I) y D 0)
    (hx : AgreeAtPoint (divisorSheaf p I) x.val D (scalarDivisor p I (baseObject X) a))

omit [IsIntegral X] [IsDominant p] [IsPreimmersion p] [NoetherianSpace X]
  [IsSchemeTheoreticallyDominant p] [QuasiCompact p] in
private theorem scalar_zero_punctured {R : Finset (closedPoints X)}
    (c : (M).obj.obj (op (testObj (punctured R))))
    (hc : (milnorToRational p I).hom.app _ c = rationalSection p (testObj (punctured R)) a) :
    (F).obj.map (j R).op ((F).obj.map (t).op (P a)) = 0 := by
  rw [testToBase_res, scalarDivisor_map]
  change (principal p I).hom.app _ (rationalSection p _ a) = 0
  rw [← hc]
  have he := (milnorDivisorComplex p I).zero
  exact (congrArg (fun f : relativeMilnor I 1 ⟶ divisorSheaf p I =>
    f.hom.app (op (testObj (punctured R))) c) he).trans (by rfl)

include hs hx hi hd in
theorem divisor_local_component :
    curveRelativeDifferential hd hi 1 (symbolOfScalar p a) x =
      closedPointLocalEquiv M x 1 (finiteSectionBoundary (milnorDivisor_shortExact p I)
        {x} ((F).obj.map (t).op D) (section_supported_at x hs)) := by
  classical
  obtain ⟨R, hr, h, c, hg, hc⟩ := exists_punctured_scalar p I hi hd x a
  let Z := P a - D
  have hz : AgreeAtPoint F x.val Z 0 := AgreeAt.sub_eq_zero_iff.mpr hx.symm
  have hs' := section_supported_at x hs
  have hd' := section_zero_of_support_subset (Finset.singleton_subset_iff.mpr hr) hs'
  have hu : (F).obj.map (j R).op ((F).obj.map (t).op Z) = 0 := by
    rw [show Z = P a - D from rfl, map_sub, map_sub, hd',
      scalar_zero_punctured p I a c hc, sub_zero]
  have ht := section_support_erase x hu hz
  let b := rationalSection p (testObj (⊤ : X.Opens)) a
  have hb : (principal p I).hom.app _ b = (F).obj.map (t).op D + (F).obj.map (t).op Z := by
    rw [← map_add, show D + Z = P a from add_sub_cancel _ _, scalarDivisor_map]
    rfl
  have he := finiteSectionBoundary_pointBoundary (milnorDivisor_shortExact p I) hd x hr
    (Finset.erase_subset x R) (Finset.notMem_erase _ _) _ _ hs' ht b hb c
    (hc.trans (rationalSection_map p (j R) a).symm)
  rw [curveRelativeDifferential_apply, ← hg]
  exact congrArg (closedPointLocalEquiv M x 1) he

open scoped DirectSum in
open Classical in
include hs hx in
theorem divisorBoundary_point :
    divisorBoundary p I D =
      localToGlobal M 1 (DirectSum.of (fun y : closedPoints X => PointH M y.val 1) x
        (curveRelativeDifferential hd hi 1 (symbolOfScalar p a) x)) := by
  rw [localToGlobal_of, divisor_local_component p I hi hd x a D hs hx,
    AddEquiv.symm_apply_apply, ← milnorDivisor_sectionBoundary]
  exact (finiteSectionBoundary_forget (milnorDivisor_shortExact p I)
    (baseObject_isTerminal X) (t) D (section_supported_at x hs)).symm

end HigherDimensionalClassFieldTheory.KatoSaito
