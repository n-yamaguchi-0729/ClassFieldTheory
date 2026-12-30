/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionCurve
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormClosed
public import Nyll.SchemeTheory.Nisnevich.MilnorResidueEquivRegular

/-! # The geometric residue from a curve on a section to the closed point -/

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

open RingMilnor.Surface IsLocalRing

variable (x : X) (j : PrimeSpectrum (X.presheaf.stalk x))
    (p : HeightOnePrime (X.presheaf.stalk x ⧸ j.asIdeal))
    [IsLocalRing (X.presheaf.stalk x ⧸ j.asIdeal)]

local notation "R" => X.presheaf.stalk x
local notation "S" => (R) ⧸ j.asIdeal
local notation "P" => overPrime j.asIdeal p.val
local notation "B" => (S) ⧸ p.val.asIdeal
local notation "v" => X.fromSpecStalk x (P)
local notation "t₁" => fromSpecStalkClosurePoint x (P)
local notation "D" => integralComponentAt (v)
local notation "g" => pointClosureResidueFieldEquiv (v) (mem_closure_fromSpecStalk x (P))

theorem closed_square
    [IsLocalRing ((X.presheaf.stalk x ⧸ j.asIdeal) ⧸ p.val.asIdeal)] :
    (g).toRingHom.comp (ResidueField.mapEquiv (curveLocalEquiv x j p.val)).toRingHom =
      (primeClosedEquiv x j).toRingHom.comp (Gersten.branchResidueEquiv p).symm.toRingHom := by
  apply RingHom.ext
  intro a
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  have he := congrArg (fun a => (g) ((D).subscheme.residue (t₁) a))
    (curveLocalEquiv_mk x j p.val r)
  refine he.trans ((pointClosureResidueFieldEquiv_residue (v) (t₁)
    (mem_closure_fromSpecStalk x (P)) r).trans ?_)
  exact (primeClosedEquiv_mk x j r).symm.trans
    (congrArg (primeClosedEquiv x j)
      ((Gersten.branchResidueEquiv p).symm_apply_apply
        (IsLocalRing.residue (S) (Ideal.Quotient.mk j.asIdeal r))).symm)

variable [IsLocallyNoetherian X] (d : ringKrullDim (X.presheaf.stalk x ⧸ j.asIdeal) = 2)
    (h : IsImmediateSpecialization (X.fromSpecStalk x (overPrime j.asIdeal p.val)) x)

/-- Undivided branch contribution at the closed point. For a regular branch
there are no restrictions on weight or norms. -/
theorem residue_at_closed (hn : IsDiscreteValuationRing (B) ∨ IsNormNatural.{u} n)
    (a : K (Kappa p) (n + 1)) :
    milnorResidue h n (RingMilnor.map (curveEquiv x j p.val).toRingHom (n + 1) a) =
      RingMilnor.map (primeClosedEquiv x j).toRingHom n (Gersten.boundaryAt d p n a) := by
  let := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (v)) (t₁)
  have := isFractionRing_stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (v)) (t₁)
  have : IsLocalRing (B) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  let e := curveLocalEquiv x j p.val
  let f := curveEquiv x j p.val
  let u := oneDimResidue (B) (Kappa p) (Gersten.curveDimension d p) n a
  have he := ResidueEquiv.oneDim_of_regular_or_natural e f (curve_square x j p.val)
    (Gersten.curveDimension d p) (ringKrullDim_closure h) hn a
  refine (congrArg (RingMilnor.map (g).toRingHom n) he.symm).trans ?_
  refine (DFunLike.congr_fun (RingMilnor.map_comp (ResidueField.mapEquiv e).toRingHom
    (g).toRingHom n) u).symm.trans ?_
  refine (congrArg (fun φ => RingMilnor.map φ n u) (closed_square x j p)).trans ?_
  exact DFunLike.congr_fun (RingMilnor.map_comp (Gersten.branchResidueEquiv p).symm.toRingHom
    (primeClosedEquiv x j).toRingHom n) u

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
