/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureGenericDiagonal
public import Nyll.SchemeTheory.Nisnevich.MilnorCurveValuations

/-! # Approximation for the first Milnor coniveau differential

For the relative Milnor sheaf of any positive degree, the generic
boundary can be prescribed independently on a finite family of
curves of a separated normal surface. This includes curves in
the modulus and curves outside it. -/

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
open MilnorSupport

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] {z : closedPoints X}
    (hd : ∀ w : closedPoints X, coheight w.val = 2)

local notation "η" => genericPoint X

open RingMilnor

variable (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "N" d:max => relative (symbolsFunctor d) I

/-- The tuple of local classes of a rational symbol on the surface. -/
def genericMilnorDiagonal (d : ℕ) :
    K X.functionField d →+ ⨁ p : PointOne X, PointH (N d) p.val 1 :=
  (genericDiagonal hd (N d)).comp (milnorGenericRelativeEquiv I hi d).symm.toAddMonoidHom

theorem genericMilnorDiagonal_apply (p : PointOne X) (d : ℕ) (a : K X.functionField d) :
    letI := curve_dvr hd p
    genericMilnorDiagonal hd I hi d a p = codimOneRelative I hi p.val d a := rfl

theorem coniveauDifferential_genericMilnorDiagonal (d : ℕ) (a : K X.functionField d) :
    coniveauDifferential (N d) 1 (genericMilnorDiagonal hd I hi d a) = 0 :=
  coniveauDifferential_genericDiagonal hd ((milnorGenericRelativeEquiv I hi d).symm a)

theorem genericMilnorDiagonal_surjective (p : PointOne X) (n : ℕ) :
    Function.Surjective (fun a => genericMilnorDiagonal hd I hi (n + 1) a p) := by
  let := curve_dvr hd p
  exact codimOneRelative_surjective_all I hi p.val n

theorem genericMilnorDiagonal_eq_iff (p : PointOne X) {a b : K X.functionField (n + 1)} :
    genericMilnorDiagonal hd I hi (n + 1) a p = genericMilnorDiagonal hd I hi (n + 1) b p ↔
      a - b ∈ stalkCongruence I p.val (n + 1) := by
  let := curve_dvr hd p
  rw [genericMilnorDiagonal_apply, genericMilnorDiagonal_apply, ← sub_eq_zero, ← map_sub,
    ← AddMonoidHom.mem_ker, codimOneRelative_ker_all I hi p.val n]

variable [X.IsSeparated]

include hd hi in
theorem curves_diagonal_surjective {S : Set (PointOne X)} (hS : S.Finite) (n : ℕ) :
    Function.Surjective (DVR.diagonal (fun p : S => X.presheaf.stalk p.val.val)
      X.functionField (fun p => I.stalkIdeal p.val.val) (n + 1)) := by
  have : Finite S := hS.to_subtype
  have (p : S) : IsDiscreteValuationRing (X.presheaf.stalk p.val.val) := curve_dvr hd p.val
  refine DVR.diagonal_surjective _ _ ?_ _ (fun p => stalkIdeal_ne_bot_of_generic I hi _) n
  intro p q hpq h
  exact hpq (Subtype.ext (Subtype.ext (eq_of_stalk_valuation_isEquiv p.val.val q.val.val h)))

theorem exists_generic_prescribed {S : Set (PointOne X)} (hS : S.Finite)
    (b : ∀ p : PointOne X, PointH (N (n + 1)) p.val 1) :
    ∃ a, ∀ p ∈ S, genericMilnorDiagonal hd I hi (n + 1) a p = b p := by
  choose r hr using fun p : PointOne X => genericMilnorDiagonal_surjective hd I hi p n (b p)
  obtain ⟨a, ha⟩ := curves_diagonal_surjective hd I hi hS n
    (fun p => QuotientAddGroup.mk (r p.val))
  refine ⟨a, fun p hp => ?_⟩
  exact ((genericMilnorDiagonal_eq_iff hd I hi p).mpr
    (QuotientAddGroup.eq_iff_sub_mem.mp (congrFun ha (⟨p, hp⟩ : S)))).trans (hr p)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
