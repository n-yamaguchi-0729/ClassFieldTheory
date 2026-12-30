/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedFlag
public import Nyll.SchemeTheory.Nisnevich.PunctureFlagPull
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldLifts

/-! # Weighted parameter classes under pointed étale pullback -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open RingMilnor RingMilnor.Surface MilnorSupport

variable [IsIntegral X] [IsNoetherian X] (P : X.Etale)
    [IsIntegral P.left] [IsNoetherian P.left] {y : P.left}

local notation "M" n:max => absolute (symbolsFunctor (n + 2)) X
local notation "I" n:max => restrictAbsoluteIso P (symbolsFunctor (n + 2))

namespace FlagChart

variable {a : ParameterFlag (X.presheaf.stalk (schemeMap P y))}
    (d : FlagChart (schemeMap P y) a)
    (c : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : ringKrullDim (X.presheaf.stalk (schemeMap P y)) = 2)

theorem chartPull_weightedCech (z : K Γ(X, d.U) n) :
    chartPull (I n) (chart_puncture c (U := d.U) le_rfl) 1 (d.weightedCech z) =
      (d.pull c hd).weightedCech (RingMilnor.map ((schemeMap P).app d.U).hom n z) := by
  let b := d.pull c hd
  let s := milnorOpenSection d.overlap (n + 2) (d.weightedSymbol z)
  let l := chart_puncture c (U := d.U) le_rfl
  have he := testOpenPull_binaryCech P d.t_le d.s_le d.cover.ge
    b.t_le b.s_le b.cover.ge (d.preimage_t c hd).ge (d.preimage_s c hd).ge l
    (d.preimage_overlap c hd).ge s
  refine (congrArg (openMap (I n).hom (b.U ⊓ awayPoint y) 1) he).trans ?_
  refine (openMap_binaryCech (I n).hom b.t_le b.s_le b.cover.ge _).trans ?_
  exact congrArg (binaryCech b.t_le b.s_le b.cover.ge _) (d.pull_weightedSection P c hd z)

theorem germPull_weightedCech (z : K Γ(X, d.U) n) :
    germPull (I n) c 1 (germ (M n) (schemeMap P y) d.h 1 (d.weightedCech z)) =
      germ (absolute (symbolsFunctor (n + 2)) P.left) y (d.pull c hd).h 1
        ((d.pull c hd).weightedCech (RingMilnor.map ((schemeMap P).app d.U).hom n z)) := by
  rw [germPull_germ]
  exact congrArg (germ (absolute (symbolsFunctor (n + 2)) P.left) y (d.pull c hd).h 1)
    (d.chartPull_weightedCech P c hd z)

end FlagChart

namespace Weighted

open LocalConiveau (flagGerm flagGerm_surjective)

variable [IsNormal X] [IsNormal P.left]
    [IsRegularLocalRing (X.presheaf.stalk (schemeMap P y))]
    [IsRegularLocalRing (P.left.presheaf.stalk y)]
    (hd : coheight (schemeMap P y) = 2) (he : coheight y = 2)
    (c : PointExcision (schemeMap P) (schemeMap P y) y)

theorem germPull_flagGerm (a : ParameterFlag (X.presheaf.stalk (schemeMap P y)))
    (z : K (X.residueField (schemeMap P y)) n) :
    germPull (I n) c 1 (flagGerm hd a n z) =
      flagGerm he (pullFlag (schemeMap P) y (dim_two_iff.mpr hd) a) n
        (RingMilnor.map ((schemeMap P).residueFieldMap y).hom n z) := by
  obtain ⟨d, b, rfl⟩ := exists_chart_of_residue _ a z
  let h := dim_two_iff.mpr hd
  rw [d.flagGerm_evaluation hd, d.germPull_weightedCech P c h, ← d.residue_pull c h]
  exact ((d.pull c h).flagGerm_evaluation he _).symm

include hd he in
theorem germPull_surjective (n : ℕ) : Function.Surjective (germPull (I n) c 1) := by
  let h := dim_two_iff.mpr hd
  let a := (nonempty_parameterFlag h).some
  intro b
  obtain ⟨z, rfl⟩ := flagGerm_surjective he (pullFlag (schemeMap P) y h a) n b
  obtain ⟨w, rfl⟩ := (map_bijective n _
    (residue_bijective_of_unique (schemeMap P) c.over c.unique)).surjective z
  exact ⟨_, germPull_flagGerm P hd he c a w⟩

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
