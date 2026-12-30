/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauGeometric
public import Nyll.SchemeTheory.Nisnevich.PunctureIntegralComponent
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType

import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormLow
import StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization
import StacksFrontier.AlgebraicGeometry.Chow.TameSymbolComparison.SectionComplex

/-! # The geometric Milnor residue in degree one is the order of vanishing -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow RingMilnor

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {p q : X}

local notation "t" h:max => pointClosurePoint p (specializes_iff_mem_closure.mp h.1)

variable [IsLocallyNoetherian X] (h : IsImmediateSpecialization p q)

theorem intEquiv_milnorResidue_of_isNagataRing [IsNagataRing (closureStalk h)]
    (a : K (X.residueField p) 1) :
    intEquiv (X.residueField q) (milnorResidue h 0 a) =
      (integralComponentAt p).subscheme.ord (Puncture.curveFunction p a).toMul (t h) := by
  let := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv p) (t h)
  have := isFractionRing_stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv p) (t h)
  have := Stacks.Normalization.module_finite_integralClosure_of_isNagataRing
    (closureStalk h) (X.residueField p) inferInstance
  let b := oneDimResidue (closureStalk h) (X.residueField p) (ringKrullDim_closure h) 0 a
  let f := pointClosureResidueFieldEquiv p (specializes_iff_mem_closure.mp h.1)
  have he : intEquiv (X.residueField q) (milnorResidue h 0 a) =
      intEquiv (IsLocalRing.ResidueField (closureStalk h)) b :=
    DFunLike.congr_fun (map_degreeZero f.toRingHom) b
  exact he.trans ((intEquiv_oneDimResidue (closureStalk h) (X.residueField p)
    (ringKrullDim_closure h) a).trans
      (ordInt_stalkAlgebraOfFunctionFieldEquiv_eq_ord (pointClosureFunctionFieldEquiv p) (t h)
        (ringKrullDim_closure h) ((toUnits a).toMul : X.residueField p) (toUnits a).toMul.ne_zero))

theorem intEquiv_milnorResidue (hX : IsNagataScheme X) (a : K (X.residueField p) 1) :
    intEquiv (X.residueField q) (milnorResidue h 0 a) =
      (integralComponentAt p).subscheme.ord (Puncture.curveFunction p a).toMul (t h) := by
  have hC := isNagataScheme_of_locallyOfFiniteType (integralComponentAt p).subschemeι hX
  have : IsNagataRing (closureStalk h) := isNagataRing_stalk_of_isNagataScheme hC (t h)
  exact intEquiv_milnorResidue_of_isNagataRing h a

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
