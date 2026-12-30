/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureFlag
public import Nyll.SchemeTheory.Nisnevich.PuncturePull
public import Nyll.SchemeTheory.Nisnevich.SliceCech

/-! # The parameter class is preserved by étale pullback

The cocycle represented on a two-parameter chart pulls back to
the cocycle of the pulled-back parameters, already on the chosen
open and hence on the punctured germ. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}

open RingMilnor RingMilnor.Surface MilnorSupport

variable [IsIntegral X] [IsNoetherian X] (P : X.Etale)
    [IsIntegral P.left] [IsNoetherian P.left] {y : P.left}

local notation "M" => absolute (symbolsFunctor 2) X
local notation "I" => restrictAbsoluteIso P (symbolsFunctor 2)

namespace FlagChart

variable {a : ParameterFlag (X.presheaf.stalk (schemeMap P y))}
    (d : FlagChart (schemeMap P y) a)
    (c : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : ringKrullDim (X.presheaf.stalk (schemeMap P y)) = 2)

theorem chartPull_cech :
    chartPull (I) (chart_puncture c (U := d.U) le_rfl) 1 d.cech = (d.pull c hd).cech := by
  let b := d.pull c hd
  let s := milnorOpenSection d.overlap 2 (symbol d.b)
  let l := chart_puncture c (U := d.U) le_rfl
  have he := testOpenPull_binaryCech P d.t_le d.s_le d.cover.ge
    b.t_le b.s_le b.cover.ge (d.preimage_t c hd).ge (d.preimage_s c hd).ge l
    (d.preimage_overlap c hd).ge s
  refine (congrArg (openMap (I).hom (b.U ⊓ awayPoint y) 1) he).trans ?_
  refine (openMap_binaryCech (I).hom b.t_le b.s_le b.cover.ge _).trans ?_
  exact congrArg (binaryCech b.t_le b.s_le b.cover.ge _) (d.pull_milnorOpenSection P c hd)

theorem germPull_cech :
    germPull (I) c 1 (germ (M) (schemeMap P y) d.h 1 d.cech) =
      germ (absolute (symbolsFunctor 2) P.left) y (d.pull c hd).h 1 (d.pull c hd).cech := by
  rw [germPull_germ]
  exact congrArg (germ (absolute (symbolsFunctor 2) P.left) y (d.pull c hd).h 1)
    (d.chartPull_cech P c hd)

end FlagChart

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
