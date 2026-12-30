/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenBase

/-! # Testing zero principal divisors on an open subscheme

The two closed fibres need not be definitionally equal. Their kernel ideals
agree, so a unit restricts to one on either precisely when it does on both.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ Y)
    {V W : Y.Etale}

private theorem appTop_eq_one_of_le {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    [IsClosedImmersion f] (h : f.ker ≤ g.ker) (b : Γ(X, ⊤)) (hb : f.appTop b = 1) :
    g.appTop b = 1 := by
  let a := IsClosedImmersion.lift f g h
  have e : f.appTop ≫ a.appTop = g.appTop :=
    (Scheme.Hom.comp_appTop a f).symm.trans
      (congrArg (fun m => Scheme.Hom.appTop m) (IsClosedImmersion.lift_fac f g h))
  rw [← e, ConcreteCategory.comp_apply, hb, map_one]

/-- Pointwise criterion on a test object with no affineness assumption. -/
theorem principal_zero_iff {Z : Scheme.{u}} (r : Z ⟶ X)
    [IsSchemeTheoreticallyDominant r] [QuasiCompact r]
    (I : X.IdealSheafData) (T : X.Etale) (s : (rationalUnits r).obj.obj (op T)) :
    (principal r I).hom.app (op T) s = 0 ↔
      ∃ b : (Γ(T.left, ⊤) : Type u)ˣ,
        (pullback.fst T.hom r).appTop b.val = fibreValue r T s ∧
        (pullback.fst T.hom I.subschemeι).appTop b.val = 1 := by
  rw [principal_eq_zero_iff]
  let W := (smallEtaleBaseChange I.subschemeι).obj T
  let M := (smallEtaleBaseChange r).obj T
  constructor
  · rintro ⟨a, rfl, ha⟩
    refine ⟨(unitSections T a).toMul, rfl, ?_⟩
    change (unitSections W ((restrictUnits I.subschemeι).hom.app (op T) a)).toMul.val = 1
    rw [ha]
    exact congrArg (fun v : Additive (Γ(W.left, ⊤) : Type u)ˣ => v.toMul.val)
      (map_zero (unitSections W))
  · rintro ⟨b, hb, hm⟩
    let a := (unitSections T).symm (Additive.ofMul b)
    exact ⟨a, (unitSections M).injective (Additive.toMul.injective (Units.ext hb)),
      (unitSections W).injective (Additive.toMul.injective (Units.ext hm))⟩

variable [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    [IsSchemeTheoreticallyDominant (p ≫ j)] [QuasiCompact (p ≫ j)]
    (I : X.IdealSheafData)

/-- The principal relation is unchanged by restricting to the open. -/
theorem principal_zero_iff_open (V : Y.Etale)
    (s : (rationalUnits (p ≫ j)).obj.obj (op (test j V))) :
    (principal (p ≫ j) I).hom.app (op (test j V)) s = 0 ↔
      (principal p (I.comap j)).hom.app (op V) (units j p V s) = 0 := by
  rw [principal_zero_iff, principal_zero_iff, fibreValue_units]
  let f := pullback.fst (test j V).hom I.subschemeι
  let g := pullback.fst V.hom (I.comap j).subschemeι
  have h : f.ker = g.ker := Scheme.IdealSheafData.comap_comp I V.hom j
  have he : (pullback.fst (test j V).hom (p ≫ j)).appTop ≫ (fibreIso j p V).hom.appTop =
      (pullback.fst V.hom p).appTop :=
    (Scheme.Hom.comp_appTop _ _).symm.trans
      (congrArg (fun m => Scheme.Hom.appTop m) (fibreIso_fst j p V))
  have hi : Function.Injective (fibreIso j p V).hom.appTop :=
    (Scheme.Γ.mapIso (fibreIso j p V).op).commRingCatIsoToRingEquiv.injective
  constructor
  · rintro ⟨b, hb, hm⟩
    refine ⟨b, ?_, appTop_eq_one_of_le f g h.le _ hm⟩
    rw [← he, ConcreteCategory.comp_apply, hb]
  · rintro ⟨b, hb, hm⟩
    refine ⟨b, hi ?_, appTop_eq_one_of_le g f h.ge _ hm⟩
    rw [← he, ConcreteCategory.comp_apply] at hb
    exact hb

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
