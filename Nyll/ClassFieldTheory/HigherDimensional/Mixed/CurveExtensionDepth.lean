/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionFunction

/-! # An ambient modulus controlling the singular local branches

On a fixed closed curve the conductor estimate applies simultaneously
at every intersection point with the modulus. A single ambient boundary
power therefore suffices for all of the local branch congruences. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito Scheme.Nisnevich

variable {X T : Scheme.{u}} {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsSeparated q] [LocallyOfFiniteType q]
    {p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ))}
    (C : ClosedCurve p) {m : CurveModel C.normalized}
    (r : CurveRestriction C.inclusion m)

open Stacks.Chow Order Scheme.Nisnevich.MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

open RingMilnor Puncture

local notation "c" => curvePoint q C r
local notation "g" => curveProjection q C r
local notation "hg" => curveProjection_isBirational q C r
local notation "W" => Scheme.Hom.opensRange r.embedding

open RingMilnor.Surface

variable (I : Modulus U)

theorem curvePoint_avoids_modulus : (c).val ∉ I.val.support :=
  (isModulus_iff U _).mp I.property _ (curvePoint_mem q C r)

theorem curveProjection_inducedModulus :
    I.val.comap ((g) ≫ (integralComponentAt (c).val).subschemeι) = (r.inducedModulus I).val := by
  rw [curveProjection_subschemeι]
  rfl

theorem componentPrincipal_of_openCongruences {N : ℕ} (a : K r.completion.functionField 1)
    (h : a ∈ openCongruences W ((r.inducedModulus I).val ^ N))
    (x : X) (hx : x ∈ I.val.support) :
    componentPrincipal I.val (c).val (g) (hg) N x ((curveFunctionEquiv q C r).symm a) := by
  apply componentPrincipal_of_global _ _ _ _ N _ hx
  intro y hy
  rw [curveProjection_inducedModulus] at hy
  rw [curveProjection_inducedModulus, curveFunctionEquiv_symm_apply]
  refine (mem_openCongruences_iff _ _ a).mp h y ?_
  exact fun hmem => (isModulus_iff W _).mp (r.inducedModulus I).property _ hmem hy

variable [IsNoetherian X]

include q in
theorem exists_inducedModulus_pow_le (N : ℕ) (hN : 0 < N) :
    ∃ n : ℕ, (r.inducedModulus (boundaryPower U n)).val ≤ (r.inducedModulus I).val ^ N := by
  have := extension_isFinite q C r
  have h : ((r.inducedModulus I).val ^ N).comap (W).ι = ⊤ := by
    obtain _ | N := N
    · exact (Nat.lt_irrefl _ hN).elim
    rw [isModulus_iff, Scheme.IdealSheafData.support_pow_succ, ← isModulus_iff]
    exact (r.inducedModulus I).property
  exact curveModulus_boundaryPower_cofinal U W r.extension r.preimage_open ⟨_, h⟩

theorem exists_curve_branch_depth (hc : coheight (c).val = 1) :
    ∃ n : ℕ, ∀ a ∈ openCongruences W (r.inducedModulus (boundaryPower U n)).val,
      ∀ (x : closedPoints X) (_ : x.val ∈ I.val.support) (hs : (c).val ⤳ x.val),
        let z : Branch x.val := ⟨(c).val, hs, hc⟩
        z.unitOfPrime z.prime z.point_prime ((curveFunctionEquiv q C r).symm a) ∈
          branchPrincipal (I.val.stalkIdeal x.val) z.prime := by
  obtain ⟨N, hN, h⟩ := exists_component_branch_depth I.val (c)
    (curvePoint_avoids_modulus q C r I) hc (g) (hg)
  obtain ⟨n, hn⟩ := exists_inducedModulus_pow_le q C r I N hN
  refine ⟨n, fun a ha x hx hs => h x hx hs _ ?_⟩
  exact componentPrincipal_of_openCongruences q C r I a
    (openCongruences_mono W _ hn ha) x.val hx

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
