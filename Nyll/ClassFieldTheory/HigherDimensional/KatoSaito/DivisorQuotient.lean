/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.RationalSections
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # A multiplicative divisor presentation of the connecting homomorphism

The chosen presentation must send the divisor of each rational scalar to
the specified diagonal. This determines the induced isomorphism and both
of its evaluation formulas.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Diagonal

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    [IsSchemeTheoreticallyDominant p] [QuasiCompact p] (I : X.IdealSheafData)
    {C : Type*} [CommGroup C] (δ : Kˣ →* C) (e : globalDivisors p I ≃+ Additive C)
    (he : ∀ a : Additive Kˣ, e (scalarDivisor p I (baseObject X) a) = Additive.ofMul (δ a.toMul))

local notation "G" => globalDivisors p I
local notation "P" => scalarDivisor p I (baseObject X)

/-- The ray divisor class of a global divisor section. -/
def divisorClass : G →+ Additive (C ⧸ δ.range) :=
  (QuotientGroup.mk' δ.range).toAdditive.comp e.toAddMonoidHom

omit [IsSchemeTheoreticallyDominant p] [QuasiCompact p] in
theorem divisorClass_apply (B : G) :
    (divisorClass p I δ e B).toMul =
      QuotientGroup.mk (e B).toMul := rfl

omit [IsSchemeTheoreticallyDominant p] [QuasiCompact p] in
theorem divisorClass_surjective : Function.Surjective (divisorClass p I δ e) := by
  intro c
  obtain ⟨y, hd⟩ := QuotientGroup.mk_surjective c.toMul
  obtain ⟨B, hD⟩ := e.surjective (Additive.ofMul y)
  refine ⟨B, Additive.toMul.injective ?_⟩
  rw [divisorClass_apply, hD]
  exact hd

omit [IsSchemeTheoreticallyDominant p] [QuasiCompact p] in
include he in
/-- A cohomological divisor represents the trivial ray divisor class if
and only if it comes from a global rational function. -/
theorem divisorClass_eq_zero_iff (B : G) :
    divisorClass p I δ e B = 0 ↔ ∃ t, globalPrincipal p I t = B := by
  change (divisorClass p I δ e B).toMul = 1 ↔ _
  rw [divisorClass_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨globalRational p (Additive.ofMul a), e.injective ?_⟩
    change e (P (Additive.ofMul a)) = _
    rw [he]
    exact Additive.toMul.injective ha
  · rintro ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := (globalRational p).surjective t
    refine ⟨a.toMul, ?_⟩
    change _ = (e (P a)).toMul
    rw [he]
    rfl

/-- The diagonal presentation of divisors modulo global scalars. -/
def quotientEquiv :
    divisorClasses p I ≃+ Additive (C ⧸ δ.range) :=
  (QuotientAddGroup.quotientAddEquivOfEq (show (globalPrincipal p I).hom.range =
      (divisorClass p I δ e).ker from AddSubgroup.ext fun B =>
        (divisorClass_eq_zero_iff p I δ e he B).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (divisorClass_surjective p I δ e))

/-- The finite-modulus ray divisor class group and the Kato–Saito
cohomology group at the associated ideal sheaf are canonically isomorphic. -/
def cohomologyEquiv : Additive (C ⧸ δ.range) ≃+ Classes I 1 :=
  (quotientEquiv p I δ e he).symm.trans (divisorClassesEquiv p I)

theorem cohomologyEquiv_divisorClass (B : G) :
    cohomologyEquiv p I δ e he (divisorClass p I δ e B) = divisorBoundary p I B := by
  change divisorClassesEquiv p I ((quotientEquiv p I δ e he).symm
    (quotientEquiv p I δ e he (QuotientAddGroup.mk B))) = _
  rw [AddEquiv.symm_apply_apply, divisorClassesEquiv_mk]

theorem cohomologyEquiv_symm_divisorBoundary (B : G) :
    (cohomologyEquiv p I δ e he).symm (divisorBoundary p I B) = divisorClass p I δ e B :=
  (cohomologyEquiv p I δ e he).symm_apply_eq.mpr
    (cohomologyEquiv_divisorClass p I δ e he B).symm

theorem cohomologyEquiv_mk (y : C) :
    cohomologyEquiv p I δ e he (Additive.ofMul (QuotientGroup.mk y)) =
      divisorBoundary p I (e.symm (Additive.ofMul y)) := by
  rw [← cohomologyEquiv_divisorClass p I δ e he]
  refine congrArg (cohomologyEquiv p I δ e he) ?_
  apply Additive.toMul.injective
  rw [divisorClass_apply]
  exact (congrArg (fun c : Additive C =>
    (QuotientGroup.mk c.toMul : C ⧸ δ.range))
    (e.apply_symm_apply (Additive.ofMul y))).symm

end HigherDimensionalClassFieldTheory.KatoSaito.Diagonal
