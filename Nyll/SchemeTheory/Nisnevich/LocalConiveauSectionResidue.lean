/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionField
public import Nyll.SchemeTheory.Nisnevich.MilnorResidueEquivDvr

/-! # The geometric residue along a regular arrow on a section -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow IsRegularLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {s : ℕ}

open RingMilnor

namespace Section

variable (x : X) (j : PrimeSpectrum (X.presheaf.stalk x))
    (p : PrimeSpectrum (X.presheaf.stalk x ⧸ j.asIdeal))

local notation "R" => X.presheaf.stalk x
local notation "S" => (R) ⧸ j.asIdeal
local notation "w" => X.fromSpecStalk x j
local notation "v" => X.fromSpecStalk x (overPrime j.asIdeal p)
local notation "θ" => quotStalkEquivClosureStalk x j
local notation "Z" => IdealSheafData.subscheme (integralComponentAt (w))
local notation "ι" => IdealSheafData.subschemeι (integralComponentAt (w))
local notation "t" => fromSpecStalkClosurePoint x j
local notation "u₀" => pointClosurePoint (w) (Specializes.mem_closure (specializes_over x j p))
local notation "A" => Localization.AtPrime p.asIdeal

variable [IsDiscreteValuationRing (Localization.AtPrime p.asIdeal)]
    (h : IsImmediateSpecialization (X.fromSpecStalk x j)
      (X.fromSpecStalk x (overPrime j.asIdeal p)))

theorem closure_regular : IsDiscreteValuationRing (closureStalk h) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (localEquiv x j p)

variable [IsLocallyNoetherian X]

/-- The ordinary tame residue on the section computes the geometric residue. -/
theorem residue_on_section (a : K (FractionRing (S)) (n + 1)) :
    milnorResidue h n (RingMilnor.map (primeFieldEquiv x j (FractionRing (S))).toRingHom
      (n + 1) a) =
      RingMilnor.map (curveEquiv x j p).toRingHom n
        (tameResidue (A) (FractionRing (S)) n a) := by
  let := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (u₀)
  have := isFractionRing_stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (w)) (u₀)
  have : IsDiscreteValuationRing ((Z).presheaf.stalk (u₀)) := closure_regular x j p h
  let e := localEquiv x j p
  let f := primeFieldEquiv x j (FractionRing (S))
  let g := pointClosureResidueFieldEquiv (w) (specializes_over x j p).mem_closure
  have he := ResidueEquiv.tame e f (field_square x j p) a
  let b := RingMilnor.map f.toRingHom (n + 1) a
  have hu : milnorResidue h n b =
      RingMilnor.map g.toRingHom n
        (tameResidue ((Z).presheaf.stalk (u₀)) (X.residueField (w)) n b) := by
    exact congrArg (RingMilnor.map g.toRingHom n)
      (DFunLike.congr_fun (oneDimResidue_eq_tameResidue (B := (Z).presheaf.stalk (u₀))
        (X.residueField (w)) n) b)
  refine hu.trans ((congrArg (RingMilnor.map g.toRingHom n) he.symm).trans ?_)
  exact (DFunLike.congr_fun (RingMilnor.map_comp
    (IsLocalRing.ResidueField.mapEquiv e).toRingHom g.toRingHom n)
      (tameResidue (A) (FractionRing (S)) n a)).symm

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
