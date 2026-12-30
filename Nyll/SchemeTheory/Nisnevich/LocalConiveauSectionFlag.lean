/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionTerms
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenCurveMap

/-! # Residue along the regular curve of a local flag -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow IsRegularLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {s : ℕ}

local notation "R" => X.presheaf.stalk x

open RingMilnor RingMilnor.Surface DirectSum

attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

namespace Section

variable {J : Ideal (X.presheaf.stalk x)} (hj : RegularSection J 2)

local notation "S" => (R) ⧸ J
local notation "j" => (PrimeSpectrum.mk J hj.isPrime : PrimeSpectrum (R))

variable (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))

include hd in
theorem local_dimension : ringKrullDim (R) = ((r + 2 : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_stalk_eq_coheight, hd, WithBot.coe_natCast]

include hj in
theorem closed_map (a : K (R) n) :
    letI := hj.1
    RingMilnor.map (primeClosedEquiv x (j)).toRingHom n
      (RingMilnor.map (IsLocalRing.residue (S)) n (RingMilnor.map (Ideal.Quotient.mk J) n a)) =
        RingMilnor.map (IsLocalRing.residue (R)) n a := by
  have := hj.1
  let e := (primeClosedEquiv x (j)).toRingHom
  let m := (IsLocalRing.residue (S)).comp (Ideal.Quotient.mk J)
  have he : e.comp m = IsLocalRing.residue (R) := RingHom.ext (primeClosedEquiv_mk x (j))
  refine (congrArg (RingMilnor.map e n)
    (DFunLike.congr_fun
      (RingMilnor.map_comp (Ideal.Quotient.mk J) (IsLocalRing.residue (S)) n) a).symm).trans ?_
  exact (DFunLike.congr_fun (RingMilnor.map_comp m e n) a).symm.trans
    (congrArg (fun φ => RingMilnor.map φ n a) he)

variable [IsLocallyNoetherian X] [IsRegularLocalRing (X.presheaf.stalk x)]

/-- The regular curve in a flag has the expected residue in ambient coordinates. -/
theorem residue_flag :
    letI := hj.1
    ∀ (f : ParameterFlag (S)) (a : K (Kappa f.branch) (n + 1)),
      milnorResidue (immediate_of_coheight (branch hj hd f.branch).property.2 hd
          (branch hj hd f.branch).property.1) n
        (RingMilnor.map (curveEquiv x (j) f.branch.val).toRingHom (n + 1) a) =
        RingMilnor.map (primeClosedEquiv x (j)).toRingHom n
          (Gersten.regularBoundary f n a) := by
  have := hj.1
  intro f a
  have he := residue_at_closed x (j) f.branch (dimension hj)
    (immediate_of_coheight (branch hj hd f.branch).property.2 hd
      (branch hj hd f.branch).property.1) (.inl f.dvr) a
  have hv := f.dvr
  exact he.trans (congrArg (RingMilnor.map (primeClosedEquiv x (j)).toRingHom n)
    (Gersten.boundaryAt_of_dvr (dimension hj) f.branch a))

theorem residue_flagTerm :
    letI := hj.1
    ∀ (f : ParameterFlag (S)) (a : K (R) n),
      milnorResidue (immediate_of_coheight (branch hj hd f.branch).property.2 hd
          (branch hj hd f.branch).property.1) n
        (RingMilnor.map (curveEquiv x (j) f.branch.val).toRingHom (n + 1)
          (Gersten.flagTerm f (RingMilnor.map (Ideal.Quotient.mk J) n a))) =
        RingMilnor.map (IsLocalRing.residue (R)) n a := by
  have := hj.1
  intro f a
  refine (residue_flag hj hd f _).trans ?_
  refine (congrArg (RingMilnor.map (primeClosedEquiv x (j)).toRingHom n)
    (Gersten.regularBoundary_flagTerm f (RingMilnor.map (Ideal.Quotient.mk J) n a))).trans ?_
  exact closed_map hj a

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
