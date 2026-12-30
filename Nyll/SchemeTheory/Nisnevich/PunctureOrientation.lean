/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureFlagPull

/-! # Étale invariance of the order on punctured germs

Any regular flag gives order one. The pulled-back flag is again
regular and represents the pulled-back germ, so the order maps
intertwine pullback with the identity of the integers. -/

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

variable [IsNormal X] [IsNormal P.left]
    [IsRegularLocalRing (X.presheaf.stalk (schemeMap P y))]
    [IsRegularLocalRing (P.left.presheaf.stalk y)]
    (hd : coheight (schemeMap P y) = 2) (he : coheight y = 2)
    (c : PointExcision (schemeMap P) (schemeMap P y) y)

theorem germOrder_germPull (z : Germ (M) (schemeMap P y) 1) :
    germOrder he (germPull (I) c 1 z) = germOrder hd z := by
  let h := dim_two_iff.mpr hd
  let a := (nonempty_parameterFlag h).some
  let d := (nonempty_flagChart (schemeMap P y) a).some
  have e : z = germOrder hd z • germ (M) (schemeMap P y) d.h 1 d.cech := by
    apply (germOrder hd).injective
    rw [map_zsmul, d.germOrder_cech, zsmul_eq_mul, Int.cast_id, mul_one]
  exact (congrArg (fun b => germOrder he (germPull (I) c 1 b)) e).trans (by
    rw [map_zsmul, d.germPull_cech P c h, map_zsmul, (d.pull c h).germOrder_cech,
      zsmul_eq_mul, Int.cast_id, mul_one])

include hd he in
theorem germPull_bijective : Function.Bijective (germPull (I) c 1) := by
  constructor
  · intro z w e
    apply (germOrder hd).injective
    rw [← germOrder_germPull P hd he c z, ← germOrder_germPull P hd he c w, e]
  · intro z
    refine ⟨(germOrder hd).symm (germOrder he z), (germOrder he).injective ?_⟩
    rw [germOrder_germPull P hd he c, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
