/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureOrientation
public import Nyll.SchemeTheory.Nisnevich.PunctureTransfer

/-! # Purity in degree two at a regular point

The degree-two Nisnevich local cohomology of the Milnor K₂ sheaf
at a regular point of codimension two is canonically the integers.
No henselian assumption or condition on the residue field is needed.
A regular flag gives the inverse image of one by two boundaries. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "R" => X.presheaf.stalk x

variable [IsRegularLocalRing (X.presheaf.stalk x)]

include hd in
theorem germBoundary_bijective : Function.Bijective (germBoundary (M) x 1) := by
  apply germBoundary_bijective_of_charts
  intro P hI hN y c
  have hl : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian (schemeMap P)
  have hn : IsNoetherian P.left := {}
  have ho : IsNormal P.left := isNormal_of_etale (schemeMap P)
  obtain rfl : x = schemeMap P y := c.over.symm
  have hr := stalk_regular (schemeMap P) y
  have he := dim_two_iff.mp (stalk_dimension_two (schemeMap P) y (dim_two_iff.mpr hd))
  exact ⟨_, restrictAbsoluteIso P (symbolsFunctor 2), germPull_bijective P hd he c⟩

/-- The order at a regular codimension-two point. -/
def pointOrder : PointH (M) x 2 ≃+ ℤ :=
  (AddEquiv.ofBijective (germBoundary (M) x 1) (germBoundary_bijective hd)).symm.trans
    (germOrder hd)

theorem pointOrder_boundary (z : Germ (M) x 1) :
    pointOrder hd (germBoundary (M) x 1 z) = germOrder hd z :=
  congrArg (germOrder hd) ((AddEquiv.ofBijective (germBoundary (M) x 1)
    (germBoundary_bijective hd)).symm_apply_apply z)

theorem pointOrder_localBoundary (h : x ∈ U) (a : OpenH (M) (U ⊓ awayPoint x) 1) :
    pointOrder hd (pointClass (M) x h 2 (localBoundary (M) x U 1 a)) =
      germOrder hd (germ (M) x h 1 a) :=
  (congrArg (pointOrder hd) (germBoundary_germ h a).symm).trans (pointOrder_boundary hd _)

namespace FlagChart

variable {a : ParameterFlag (X.presheaf.stalk x)} (d : FlagChart x a)

/-- The local symbol class given by the two parameters of a regular flag. -/
def localSymbol : PointH (M) x 2 :=
  pointClass (M) x d.h 2 (localBoundary (M) x d.U 1 d.cech)

theorem pointOrder_localSymbol : pointOrder hd d.localSymbol = 1 :=
  (pointOrder_localBoundary hd d.h d.cech).trans (d.germOrder_cech hd)

theorem pointOrder_symm_one : (pointOrder hd).symm 1 = d.localSymbol :=
  ((pointOrder hd).symm_apply_eq.mpr (d.pointOrder_localSymbol hd).symm)

include hd in
theorem localSymbol_eq {b : ParameterFlag (X.presheaf.stalk x)} (e : FlagChart x b) :
    d.localSymbol = e.localSymbol :=
  (d.pointOrder_symm_one hd).symm.trans (e.pointOrder_symm_one hd)

end FlagChart

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
