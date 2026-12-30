/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionField

/-! # Field coordinates for the curve on a section -/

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
local notation "P" => overPrime j.asIdeal p
local notation "B" => (S) ⧸ p.asIdeal
local notation "D" => (integralComponentAt (v))
local notation "t₁" => fromSpecStalkClosurePoint x (P)

/-- The curve quotient of the section is its geometric local ring. -/
def curveLocalEquiv : (B) ≃+* (D).subscheme.presheaf.stalk (t₁) :=
  (quotientEquiv j.asIdeal p).symm.trans (quotStalkEquivClosureStalk x (P))

theorem curveLocalEquiv_mk (a : R) :
    curveLocalEquiv x j p (Ideal.Quotient.mk p.asIdeal (Ideal.Quotient.mk j.asIdeal a)) =
      ((D).subschemeι.stalkMap (t₁)).hom a :=
  congrArg (quotStalkEquivClosureStalk x (P))
    ((quotientEquiv j.asIdeal p).symm_apply_apply (Ideal.Quotient.mk (P).asIdeal a))

theorem curve_square :
    letI := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (v)) (t₁)
    (algebraMap ((D).subscheme.presheaf.stalk (t₁)) (X.residueField (v))).comp
        (curveLocalEquiv x j p).toRingHom =
      (curveEquiv x j p).toRingHom.comp
        (algebraMap (B) (IsLocalRing.ResidueField (A))) := by
  let := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv (v)) (t₁)
  apply RingHom.ext
  intro b
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine Eq.trans ?_ (curveEquiv_mk x j p a).symm
  exact (congrArg (algebraMap ((D).subscheme.presheaf.stalk (t₁)) (X.residueField (v)))
      (curveLocalEquiv_mk x j p a)).trans
    (pointClosureFunctionFieldEquiv_algebraMap_stalkMap (v) (t₁)
      (specializes_fromSpecStalk x _) a)

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
