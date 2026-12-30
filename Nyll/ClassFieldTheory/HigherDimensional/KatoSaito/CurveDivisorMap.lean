/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveValues
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenGeneric
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen

/-! # From divisor sections to a finite family of local ray classes -/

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

variable [SmoothOfRelativeDimension 1 (j ≫ d)]

local notation "Δ" => @modulusDivisors k K _ _ β₀ m₀

include d in
omit [IsProper d] [IsCurve k (j ≫ d)] [SmoothOfRelativeDimension 1 (j ≫ d)] in
theorem divisor_zero_generic (B : G) : AgreeAtPoint F (genericPoint D) B 0 := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (X := D) (U := ⊤)
    (x := genericPoint D) (show genericPoint D ∈ (⊤ : D.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have := SmoothOfRelativeDimension.isDedekindDomain_sections d hU
  exact OpenBase.generic_zero_of_chart I (Set.range_nonempty j) η hU B

theorem finite_localValue_support (B : G) : {w | localValue d j I B w ≠ 1}.Finite := by
  let _ : Algebra k K := β₀
  let _ := Wiesend.curveFunctionField (j ≫ d)
  obtain ⟨U, hU, a, h⟩ := exists_scalar_on_dense_open η I.val B
  have hi : Function.Injective (fun w : V => ξ w) :=
    fun _ _ he => (E).symm.injective (Subtype.ext he)
  have hs := (finite_compl_of_isOpen d U ⟨_, hU⟩).preimage hi.injOn
  refine (hs.union (finite_notMem_congruenceAt m₀ a.toMul)).subset ?_
  intro w hw
  by_contra he
  obtain ⟨hx, ha⟩ := not_or.mp he
  have hx' : ξ w ∈ U := not_not.mp hx
  exact hw ((localValue_eq_one_iff d j I B w).mpr
    ((h _ hx').trans ((scalar_zero_at_iff d j I w a).mpr (not_not.mp ha))))

/-- Evaluation in local quotients at the places of the open curve's field. -/
def toModulusDivisors : G →+ Additive (Δ) where
  toFun B := Additive.ofMul ⟨localValue d j I B, finite_localValue_support d j I B⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    funext w
    exact (localValue_eq_one_iff d j I _ w).mpr (AgreeAt.of_eq rfl)
  map_add' B C := by
    apply Additive.toMul.injective
    apply Subtype.ext
    funext w
    exact localValue_add d j I B C w

theorem toModulusDivisors_apply (B : G) (w : V) :
    (toModulusDivisors d j I B).toMul.val w = localValue d j I B w := rfl

theorem toModulusDivisors_scalar (a : Additive (K)ˣ) :
    let _ : Algebra k K := β₀
    let _ := Wiesend.curveFunctionField (j ≫ d)
    toModulusDivisors d j I (P a) = Additive.ofMul (diag m₀ a.toMul) := by
  intro alg fld
  apply Additive.toMul.injective
  apply Subtype.ext
  funext w
  exact localValue_scalar d j I a w

theorem toModulusDivisors_injective : Function.Injective (toModulusDivisors d j I) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro B hB
  apply sections_ext_at_residueFields
  intro x
  by_cases hx : x = genericPoint D
  · subst x
    exact divisor_zero_generic d j I B
  · let y : closedPoints D := ⟨x, AlgebraicCurve.isClosed_singleton_of_ne_genericPoint d x hx⟩
    have h := (localValue_eq_one_iff d j I B ((E) y)).mp
      (congrArg (fun c : Additive (Δ) => c.toMul.val ((E) y)) hB)
    rw [Equiv.symm_apply_apply] at h
    exact h

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
