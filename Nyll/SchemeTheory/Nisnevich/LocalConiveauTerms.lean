/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauGeneration
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauExact

/-! # The complex of point cohomology groups in the local scheme -/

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

/-- One term in the local coniveau complex. -/
abbrev Terms (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : X) (r n : ℕ) :=
  ⨁ p : Stratum x r, PointH F p.val n

variable [NoetherianSpace X]

/-- Sum of the point-to-point connecting morphisms for adjacent strata. -/
def termBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : X)
    (r n : ℕ) : Terms F x r n →+ Terms F x (r + 1) (n + 1) :=
  (layerEquiv F x (r + 1) (n + 1)).symm.toAddMonoidHom.comp
    ((differential F x r n).comp (layerEquiv F x r n).toAddMonoidHom)

theorem layerEquiv_termBoundary (c : Terms F x r n) :
    layerEquiv F x (r + 1) (n + 1) (termBoundary F x r n c) =
      differential F x r n (layerEquiv F x r n c) :=
  AddEquiv.apply_symm_apply _ _

theorem termBoundary_termBoundary (c : Terms F x r n) :
    termBoundary F x (r + 1) (n + 1) (termBoundary F x r n c) = 0 := by
  apply (layerEquiv F x (r + 2) (n + 2)).injective
  rw [layerEquiv_termBoundary, layerEquiv_termBoundary, differential_differential, map_zero]

open Classical in
theorem termBoundary_of (p : Stratum x r) (q : Stratum x (r + 1)) (a : PointH F p.val n) :
    termBoundary F x r n (DirectSum.of (fun z : Stratum x r => PointH F z.val n) p a) q =
      component q F (n + 1) (differential F x r n (includePoint p F n a)) := by
  change (layerEquiv F x (r + 1) (n + 1)).symm
    (differential F x r n (sumPoints F x r n
      (DirectSum.of (fun z : Stratum x r => PointH F z.val n) p a))) q = _
  rw [sumPoints_of, layerEquiv_symm_apply]

/-- Map from the last term to the cohomology of the punctured local scheme. -/
def termsToGerm (hd : coheight x = ((r + 1 : ℕ) : ℕ∞))
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Terms F x r n →+ Germ F x n :=
  (toGerm hd F n).comp (layerEquiv F x r n).toAddMonoidHom

theorem termsToGerm_apply (hd : coheight x = ((r + 1 : ℕ) : ℕ∞)) (a : Terms F x r n) :
    termsToGerm hd F n a = toGerm hd F n (layerEquiv F x r n a) := rfl

open Classical in
theorem termsToGerm_of (hd : coheight x = ((r + 1 : ℕ) : ℕ∞)) (p : Stratum x r)
    (a : PointH F p.val n) :
    termsToGerm hd F n (DirectSum.of (fun z : Stratum x r => PointH F z.val n) p a) =
      toGerm hd F n (includePoint p F n a) :=
  congrArg (toGerm hd F n) (sumPoints_of p a)

theorem termsToGerm_termBoundary (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))
    (a : Terms F x r n) :
    termsToGerm hd F (n + 1) (termBoundary F x r n a) = 0 := by
  rw [termsToGerm_apply, layerEquiv_termBoundary, toGerm_differential]

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
