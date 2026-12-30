/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauPrime
public import Nyll.SchemeTheory.Nisnevich.MilnorResidueEquivRegular
public import Nyll.SchemeTheory.Nisnevich.PunctureCohomology

/-! # Comparison of geometric and local-ring Milnor residues on a surface -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow RingMilnor RingMilnor.Surface IsLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (hd : coheight x = 2) (p : HeightOnePrime (X.presheaf.stalk x))

local notation "R" => X.presheaf.stalk x
local notation "A" => (R) ⧸ p.val.asIdeal
local notation "z" => pointOfHeightOnePrime p
local notation "ε" => ResidueField.mapEquiv (localizationEquivStalkOfHeightOnePrime p)
local notation "θ" => quotEquivStalkClosurePointOfHeightOnePrime p

local notation "H" => primeImmediate hd p
local notation "d" => Puncture.dim_two_iff.mpr hd

variable [IsLocallyNoetherian X]

theorem milnorResidue_prime (hn : IsDiscreteValuationRing (X.presheaf.stalk x ⧸ p.val.asIdeal) ∨
    IsNormNatural.{u} n) (a : K (X.residueField (z)) (n + 1)) :
    milnorResidue (H) n a =
      Gersten.boundaryAt (d) p n (Puncture.Weighted.stalkBranchEquiv x p n a) := by
  let := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (z))
    (pointClosurePoint (z) (specializes_iff_mem_closure.mp (H).1))
  have := isFractionRing_stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (z))
    (pointClosurePoint (z) (specializes_iff_mem_closure.mp (H).1))
  have : IsLocalRing (A) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  let e : (A) ≃+* closureStalk (H) := θ
  let f : Kappa p ≃+* X.residueField (z) := ε
  let g := pointClosureResidueFieldEquiv (z) (specializes_iff_mem_closure.mp (H).1)
  let b := Puncture.Weighted.stalkBranchEquiv x p n a
  have he := ResidueEquiv.oneDim_of_regular_or_natural e f (prime_fraction_square hd p)
    (Gersten.curveDimension (d) p) (ringKrullDim_closure (H)) hn b
  have hf : RingMilnor.map f.toRingHom (n + 1) b = a := prime_coefficient_map p a
  rw [hf] at he
  refine (congrArg (RingMilnor.map g.toRingHom n) he.symm).trans ?_
  let u := oneDimResidue (A) (Kappa p) (Gersten.curveDimension (d) p) n b
  exact (DFunLike.congr_fun (RingMilnor.map_comp (ResidueField.mapEquiv e).toRingHom g.toRingHom n)
    u).symm.trans (congrArg (fun φ => RingMilnor.map φ n u) (prime_residue_square hd p))

theorem milnorResidue_prime_low (hn : n ≤ 1) (a : K (X.residueField (z)) (n + 1)) :
    milnorResidue (H) n a =
      Gersten.boundaryAt (d) p n (Puncture.Weighted.stalkBranchEquiv x p n a) := by
  refine milnorResidue_prime hd p (.inr ?_) a
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact isNormNatural_zero
  · exact isNormNatural_one

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
