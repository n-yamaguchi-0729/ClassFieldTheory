/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLocalization
public import Nyll.SchemeTheory.Nisnevich.PunctureBoundary

/-! # Point-to-point residues of the local coniveau complex

Every matrix component is the intrinsic residue obtained by puncturing
the local scheme of the target point. Nonincident components vanish.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

open Puncture (Germ)

open Puncture (germBoundary germBoundary_germ)

variable [NoetherianSpace X]

/-- The residue from a codimension-`r` generization to a point of codimension `r + 1`. -/
def residue (hd : coheight x = ((r + 1 : ℕ) : ℕ∞)) (p : Stratum x r)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    PointH F p.val n →+ PointH F x (n + 1) :=
  (germBoundary F x n).comp ((toGerm hd F n).comp (includePoint p F n))

theorem project_pairBoundary (q : Stratum x (r + 1)) (a : PairH F P n) :
    project q F P.nextPair (n + 1) (pairBoundary F P n a) =
      germBoundary F q.val n (openGerm q.property.2 (P.cover.localize q.property.1) F n
        (pairForget F P n a)) := by
  obtain ⟨U, h, i⟩ := (P.cover.localize q.property.1).exists_puncture q.property.2
  rw [project_apply q h le_top i, openGerm_apply q.property.2 _ h i, germBoundary_germ]
  exact congrArg (pointClass F q.val h (n + 1))
    (relBoundary_res inf_le_left P.nextPair.le i le_top (pairForget F P n a)).symm

theorem component_differential (q : Stratum x (r + 1)) (a : Layer F x r n) :
    component q F (n + 1) (differential F x r n a) =
      germBoundary F q.val n (toGerm q.property.2 F n (localize q.property.1 F r n a)) := by
  obtain ⟨P, b, rfl⟩ := exists_layerClass a
  rw [differential_class, component_class, project_pairBoundary, localize_class]
  exact congrArg (germBoundary F q.val n)
    (toGerm_class q.property.2 (P := P.localize q.property.1) (F := F) (n := n) b).symm

open Classical in
theorem termBoundary_of_specializes (p : Stratum x r) (q : Stratum x (r + 1))
    (h : p.val ⤳ q.val) (a : PointH F p.val n) :
    termBoundary F x r n (DirectSum.of (fun z : Stratum x r => PointH F z.val n) p a) q =
      residue q.property.2 ⟨p.val, h, p.property.2⟩ F n a := by
  rw [termBoundary_of, component_differential, localize_includePoint_of_specializes _ p h]
  rfl

open Classical in
theorem termBoundary_of_not_specializes (p : Stratum x r) (q : Stratum x (r + 1))
    (h : ¬ p.val ⤳ q.val) (a : PointH F p.val n) :
    termBoundary F x r n (DirectSum.of (fun z : Stratum x r => PointH F z.val n) p a) q = 0 := by
  rw [termBoundary_of, component_differential, localize_includePoint_of_not_specializes _ p h,
    map_zero, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
