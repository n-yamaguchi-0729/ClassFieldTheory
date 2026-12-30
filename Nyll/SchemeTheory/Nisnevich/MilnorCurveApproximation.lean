/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCurveValuations
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBoundaryFinite

/-! # Weak approximation for Milnor classes on a separated normal curve

Choose any finite set of closed points and nonzero local ideals. In
positive degree simultaneous reduction onto the congruence quotients
is surjective. In particular all boundary terms may be removed at once.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]

variable [IsLocallyNoetherian X] [IsNormal X] (hd : height (genericPoint X) = 1)

include hd in
theorem curveDiagonal_surjective {ι : Type*} [Finite ι] (p : ι → closedPoints X)
    (hp : Function.Injective p) (J : ∀ i, Ideal (X.presheaf.stalk (p i).val))
    (hJ : ∀ i, J i ≠ ⊥) (n : ℕ) :
    Function.Surjective (DVR.diagonal (fun i => X.presheaf.stalk (p i).val)
      X.functionField J (n + 1)) := by
  have (i : ι) : IsDiscreteValuationRing (X.presheaf.stalk (p i).val) :=
    dvr_closedPoint hd (p i)
  refine DVR.diagonal_surjective _ _ ?_ J hJ n
  intro i j hij h
  exact hij (hp (Subtype.ext (eq_of_stalk_valuation_isEquiv (p i).val (p j).val h)))

variable (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

include hd hi in
theorem boundaryDiagonal_surjective [NoetherianSpace X] (n : ℕ) :
    Function.Surjective (boundaryDiagonal I n) := by
  have := boundary_finite hd I hi
  exact curveDiagonal_surjective hd (fun x : Boundary I => x.val) Subtype.val_injective
    (fun x => I.stalkIdeal x.val.val) (fun x => stalkIdeal_ne_bot_of_generic I hi x.val.val) n

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
