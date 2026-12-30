/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveGerms
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisors

/-! # Local values of Nisnevich divisor sections at all function field places -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

attribute [local instance] Scheme.smallNisnevichGrothendieck

open EtaleFundamentalGroups TopologicalSpace

open AlgebraicCurve EtaleFundamentalGroups.Inertia Wiesend.Mixed IsLocalRing

attribute [local instance] isDominant_fromSpecStalk_genericPoint
attribute [local instance] Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    (I : Modulus j.opensRange)

local notation "E" => openSourcePlaceEquiv d j
local notation "K" => T.functionField
local notation "η" => T.fromSpecStalk (genericPoint T) ≫ j

attribute [local instance] dominant_open_generic

local notation "F" => divisorSheaf η I.val
local notation "P" => scalarDivisor η I.val (baseObject D)
local notation "G" => globalDivisors η I.val

open FunctionField.RayClass

local notation "β₀" => RingHom.toAlgebra (baseToFunctionField (j ≫ d))
local notation "V" => (@Place k K _ _ β₀)
local notation "m₀" => curvePlaceModulus d j I
local notation "ξ" w:max => Subtype.val (Equiv.symm E w)
local notation "A" w:max => ((K)ˣ ⧸ @congruenceAt k K _ _ β₀ m₀ w)

theorem scalar_zero_at_iff (w : V) (a : Additive (K)ˣ) :
    AgreeAtPoint F (ξ w) (P a) 0 ↔ a.toMul ∈ @congruenceAt k K _ _ β₀ m₀ w := by
  let _ : Algebra k K := (baseToFunctionField (j ≫ d)).toAlgebra
  have h := vertical_congruentOne_iff d j I ((E).symm w) a
  dsimp only at h
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (mem_congruenceAt_iff _ _ _).symm

theorem agree_scalars_at_iff (w : V) (a b : Additive (K)ˣ) :
    AgreeAtPoint F (ξ w) (P a) (P b) ↔
      (QuotientGroup.mk a.toMul : A w) = QuotientGroup.mk b.toMul := by
  rw [QuotientGroup.eq_iff_div_mem]
  refine Iff.trans AgreeAt.sub_eq_zero_iff.symm ?_
  rw [← map_sub P]
  exact scalar_zero_at_iff d j I w (a - b)

/-- The local ray congruence class of a section, independent of a uniformizer. -/
def localValue (B : G) (w : V) : A w :=
  QuotientGroup.mk ((stalk_germs d j I ((E).symm w)).1 B).choose.toMul

theorem localValue_eq_mk_iff (B : G) (w : V) (a : Additive (K)ˣ) :
    localValue d j I B w = QuotientGroup.mk a.toMul ↔ AgreeAtPoint F (ξ w) B (P a) := by
  have h := ((stalk_germs d j I ((E).symm w)).1 B).choose_spec
  unfold localValue
  rw [← agree_scalars_at_iff d j I w]
  exact ⟨fun t => h.trans t, fun t => h.symm.trans t⟩

theorem localValue_eq_one_iff (B : G) (w : V) :
    localValue d j I B w = 1 ↔ AgreeAtPoint F (ξ w) B 0 := by
  have h := localValue_eq_mk_iff d j I B w 0
  rw [map_zero P] at h
  exact h

theorem localValue_scalar (a : Additive (K)ˣ) (w : V) :
    localValue d j I (P a) w = QuotientGroup.mk a.toMul :=
  (localValue_eq_mk_iff d j I _ w a).mpr (AgreeAt.of_eq rfl)

theorem localValue_add (B C : G) (w : V) :
    localValue d j I (B + C) w = localValue d j I B w * localValue d j I C w := by
  obtain ⟨a, ha⟩ := (stalk_germs d j I ((E).symm w)).1 B
  obtain ⟨b, hb⟩ := (stalk_germs d j I ((E).symm w)).1 C
  rw [(localValue_eq_mk_iff d j I B w a).mpr ha, (localValue_eq_mk_iff d j I C w b).mpr hb]
  apply (localValue_eq_mk_iff d j I _ w (a + b)).mpr
  rw [map_add]
  exact ha.add hb

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
