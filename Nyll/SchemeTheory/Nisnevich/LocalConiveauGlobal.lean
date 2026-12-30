/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauResidue
public import Nyll.SchemeTheory.Nisnevich.PunctureFiniteBoundary
public import Nyll.SchemeTheory.Nisnevich.Coniveau

/-! # Compatibility of local and global coniveau residues -/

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

open Puncture (germBoundary germ exists_separating_open finiteBoundary_local)
open MilnorSupport (projection)

variable [NoetherianSpace X]

theorem toGerm_singleClass (hd : coheight x = ((r + 1 : ℕ) : ℕ∞)) (p : Stratum x r)
    (h : x ∈ U) (a : ClosureH F p.val (U ⊓ awayPoint x) n) :
    toGerm hd F n (singleClass p (Below.puncture hd h) F n a) =
      germ F x h n (closureForget F p.val (U ⊓ awayPoint x) n a) :=
  (toGerm_class hd (F := F) (n := n) (P := Pair.single (Below.puncture hd h) p) a).trans
    (openGerm_puncture hd h _)

theorem residue_class (hd : coheight x = ((r + 1 : ℕ) : ℕ∞)) (p : Stratum x r)
    (h : x ∈ U) (a : ClosureH F p.val (U ⊓ awayPoint x) n) :
    residue hd p F n (pointClass F p.val (p.mem (Below.puncture hd h)) n a) =
      germBoundary F x n (germ F x h n (closureForget F p.val (U ⊓ awayPoint x) n a)) :=
  congrArg (germBoundary F x n)
    ((congrArg (toGerm hd F n) (includePoint_class p (Below.puncture hd h) a)).trans
      (toGerm_singleClass hd p h a))

variable (w : closedPoints X) (hd : coheight w.val = ((r + 1 : ℕ) : ℕ∞))
    (p : PointOne X) (hp : p.val ⤳ w.val) (hc : coheight p.val = r)

theorem pointBoundary_residue (a : PointH F p.val n) :
    closedPointLocalEquiv F w (n + 1) (projection F w (n + 1) (pointBoundary F p n a)) =
      residue hd ⟨p.val, hp, hc⟩ F n a := by
  obtain ⟨S, b, rfl⟩ := exists_puncturedClass p a
  obtain ⟨U, h, i, j⟩ := exists_separating_open w S
  let q : Stratum w.val r := ⟨p.val, hp, hc⟩
  have e : pointClass F q.val (q.mem (Below.puncture hd h)) n (closureRes F p.val i n b) =
      puncturedClass F p S n b := pointClass_res (q.mem (Below.puncture hd h)) i b
  rw [pointBoundary_class, finiteBoundary_local w h i j, ← closureForget_res, ← e]
  exact (residue_class hd q h (closureRes F p.val i n b)).symm

open Classical in
theorem coniveauDifferential_residue (a : PointH F p.val n) :
    coniveauDifferential F n
      (DirectSum.of (fun z : PointOne X => PointH F z.val n) p a) w =
      residue hd ⟨p.val, hp, hc⟩ F n a := by
  rw [coniveauDifferential_of]
  exact pointBoundary_residue w hd p hp hc a

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
