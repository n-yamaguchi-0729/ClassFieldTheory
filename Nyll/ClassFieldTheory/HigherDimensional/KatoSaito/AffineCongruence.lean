/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorSheaf
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

/-! # The congruence condition on an affine test scheme -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {Y : Scheme.{u}}

/-- The kernel ideal of the map on sections defining a closed fibre. -/
theorem closedFibre_ker_appTop (I : X.IdealSheafData) (p : Y ⟶ X)
    [IsAffine X] [IsAffine Y] :
    RingHom.ker (pullback.fst p I.subschemeι).appTop.hom =
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).map p.appTop.hom := by
  let T : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  let S : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  calc
    _ = (pullback.fst p I.subschemeι).ker.ideal T :=
      ((pullback.fst p I.subschemeι).ker_apply T).symm
    _ = (I.comap p).ideal T := rfl
    _ = (I.ideal S).map (p.appLE ⊤ ⊤ le_top).hom :=
      Stacks.IdealSheaf.ideal_comap_appLE I p S T le_top
    _ = _ := congrArg (fun l => (I.ideal S).map (CommRingCat.Hom.hom l))
      (p.appLE_eq_app (U := ⊤))

theorem restrictUnits_eq_zero_iff_sub_one_mem (I : X.IdealSheafData) (V : X.Etale)
    [IsAffine X] [IsAffine V.left] (s : (unitSheaf X).obj.obj (op V)) :
    (restrictUnits I.subschemeι).hom.app (op V) s = 0 ↔
      (unitSections V s).toMul.val - 1 ∈
        (I.ideal ⟨⊤, isAffineOpen_top X⟩).map V.hom.appTop.hom := by
  rw [← closedFibre_ker_appTop I (show V.left ⟶ X from V.hom), RingHom.mem_ker,
    map_sub, map_one, sub_eq_zero]
  let W := (smallEtaleBaseChange I.subschemeι).obj V
  let t : (unitSheaf I.subscheme).obj.obj (op W) :=
    (restrictUnits I.subschemeι).hom.app (op V) s
  change t = 0 ↔ (unitSections W t).toMul.val = 1
  constructor
  · intro h
    rw [h, map_zero]
    rfl
  · intro h
    exact (unitSections W).injective (Additive.toMul.injective (Units.ext h))

variable (p : Y ⟶ X) [IsSchemeTheoreticallyDominant p] [QuasiCompact p]

/-- On an affine étale test scheme, a rational unit has zero class if
and only if a global unit congruent to one restricts to it. -/
theorem principal_eq_zero_iff_affine (I : X.IdealSheafData) (V : X.Etale)
    [IsAffine X] [IsAffine V.left] (s : (rationalUnits p).obj.obj (op V)) :
    (principal p I).hom.app (op V) s = 0 ↔
      ∃ b : (Γ(V.left, ⊤) : Type u)ˣ,
        (pullback.fst V.hom p).appTop b.val =
          (unitSections ((smallEtaleBaseChange p).obj V) s).toMul.val ∧
        b.val - 1 ∈ (I.ideal ⟨⊤, isAffineOpen_top X⟩).map V.hom.appTop.hom := by
  rw [principal_eq_zero_iff]
  let W := (smallEtaleBaseChange p).obj V
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact ⟨(unitSections V t).toMul, rfl,
      (restrictUnits_eq_zero_iff_sub_one_mem I V t).mp ht⟩
  · rintro ⟨b, hb, hm⟩
    let t := (unitSections V).symm (Additive.ofMul b)
    refine ⟨t, (unitSections W).injective (Additive.toMul.injective (Units.ext hb)),
      (restrictUnits_eq_zero_iff_sub_one_mem I V t).mpr hm⟩

end HigherDimensionalClassFieldTheory.KatoSaito
