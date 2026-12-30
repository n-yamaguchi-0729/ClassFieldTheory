/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointedChart
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldMap

/-! # Local boundary representatives and their change of chart -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

variable {x : closedPoints X} {y : U.left} {z : V.left}

theorem Centre.pull_boundary (c : Centre U x y) (b : Centre V x z)
    (f : V ⟶ U) (a : ClosedPointH G x 1) (s : G.obj.obj (op (openTest U (awayPoint y))))
    (hs : onFinite G U c.outside 1 a =
      supportSectionBoundary G (openInclusion U (awayPoint y)) s) :
    onFinite G V b.outside 1 a =
      supportSectionBoundary G (openInclusion V (awayPoint z))
        (G.obj.map (onOpens f (c.onOpens_le b f)).op s) := by
  let p := openInclusion V (awayPoint z)
  let q := openInclusion U (awayPoint y)
  let j := testMap (le_top : punctured {x} ≤ ⊤)
  let i := onOpens f (c.onOpens_le b f)
  have e : i ≫ q = p ≫ f := onOpens_inclusion _ _
  have h : supportMap G p q i f e 1 (onFinite G U c.outside 1 a) =
      onFinite G V b.outside 1 a :=
    supportMap_comp_of_eq p q j i f e _ _ (toOpen_top U c.outside)
      _ _ (toOpen_top V b.outside) ((terminal_open X).hom_ext _ _) a
  rw [← h, hs]
  exact (supportSectionBoundary_natural p q i f e s).symm

theorem exists_boundary_chart [IsLocallyNoetherian X] [IsNormal X]
    (x : closedPoints X) (a : ClosedPointH G x 1) :
    ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : NoetherianSpace P.left)
      (z : P.left) (c : Centre P x z) (s : G.obj.obj (op (openTest P (awayPoint z)))),
      onFinite G P c.outside 1 a =
        supportSectionBoundary G (openInclusion P (awayPoint z)) s := by
  let i := testMap (le_top : punctured {x} ≤ ⊤)
  obtain ⟨P, hP, hn, z, c, h⟩ := exists_centre_restriction x (forgetSupport G i 1 a)
  let j := openInclusion P (awayPoint z)
  have he : forgetSupport G j 1 (onFinite G P c.outside 1 a) = 0 :=
    (forgetSupport_map j i _ _ (toOpen_top P c.outside) a).trans h
  obtain ⟨b, hb⟩ := (forgetSupport_eq_zero_iff j (n := 0) _).mp he
  let e := cohomologyZeroEquiv (openTest P (awayPoint z)) G
  exact ⟨P, hP, hn, z, c, e b, hb.symm.trans
    (congrArg (connecting G j 0) (e.symm_apply_apply b).symm)⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
