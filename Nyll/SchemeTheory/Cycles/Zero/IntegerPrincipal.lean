/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.OverIntegers
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionIndependence

/-! # Principal zero-cycles over the integers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

attribute [local instance] jacobsonSpace_spec_uliftInt

variable {X Y : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

/-- The absolute dimension convention used by arithmetic class field theory. -/
theorem integer_delta_dimension_iff (n : ℕ) :
    schemeDeltaDimension integerChowSituation p = ((n : ℤ) : EInt) ↔
      topologicalKrullDim X = (n : WithBot ℕ∞) := by
  have hgen : IsGenericPoint (genericPoint X) (Set.univ : Set X) :=
    (IrreducibleSpace.isIrreducible_univ X).isGenericPoint_genericPoint isClosed_univ
  rw [schemeDeltaDimension_eq_genericPoint, topologicalKrullDim_eq_relativeDimension_toNat
    integerChowSituation integer_dimension_zero p (𝟙 X) (genericPoint X) hgen]
  let d := relativeDimension integerChowSituation.dimensionFunction p (genericPoint X)
  have h : 0 ≤ d := relativeDimension_nonneg integerChowSituation integer_dimension_zero p _
  change (d : EInt) = ((n : ℤ) : EInt) ↔ (d.toNat : WithBot ℕ∞) = (n : WithBot ℕ∞)
  constructor
  · intro he
    rw [show d = (n : ℤ) from WithBotTop.coe_injective he, Int.toNat_natCast]
  · intro he
    have : d.toNat = n := by exact_mod_cast he
    exact congrArg (fun m : ℤ => (m : EInt)) (by omega : d = (n : ℤ))

variable [QuasiCompact p] (hd : topologicalKrullDim X = 1)

/-- The local length divisor in closed-point coordinates, for both
horizontal and vertical integral curves. -/
def integerPrincipal (f : X.functionField) : ZeroCycle X :=
  let := QuasiCompact.compactSpace_of_compactSpace p
  ofCycle (principalDivisorCycle integerChowSituation p
    ((integer_delta_dimension_iff p 1).mpr hd) f).val

theorem integerPrincipal_apply (f : X.functionField) (x : closedPoints X) :
    let := p.arithmetic_locallyNoetherian
    integerPrincipal p hd f x = X.ord f x.val := rfl

theorem integerClassOf_principal {f : X.functionField} (hf : f ≠ 0) :
    IntegerChowZero.classOf p (integerPrincipal p hd f) = 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := p.arithmetic_locallyNoetherian
  apply (toChow_eq_zero_iff integerChowSituation integer_dimension_zero p _).mpr
  have he := (equiv integerChowSituation integer_dimension_zero p).apply_symm_apply
    (principalDivisorCycle integerChowSituation p ((integer_delta_dimension_iff p 1).mpr hd) f)
  exact he.symm ▸ isRationallyEquivalentToZero_principalDivisorCycle integerChowSituation p
    ((integer_delta_dimension_iff p 1).mpr hd) hf

/-- The normalization step preserves principal cycles by pushforward. -/
theorem push_integerPrincipal_of_birational [IsIntegral Y]
    (ν : Y ⟶ X) [IsDominant ν] [IsProper ν] (hb : IsBirational ν)
    (hy : topologicalKrullDim Y = 1) (f : X.functionField) (hf : f ≠ 0) :
    let := p.arithmetic_jacobson
    push ν (integerPrincipal (ν ≫ p) hy (dominantFunctionFieldMap ν f)) =
      integerPrincipal p hd f := by
  intro jac
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := QuasiCompact.compactSpace_of_compactSpace ν
  let := (dominantFunctionFieldMap ν).toAlgebra
  have hbij : Function.Bijective (algebraMap X.functionField Y.functionField) :=
    bijective_dominantFunctionFieldMap_of_isBirational ν hb
  have hne := (map_ne_zero_iff _ hbij.1).mpr hf
  have he := properPushforward_principalDivisorCycle integerChowSituation (ν ≫ p) p
    ((integer_delta_dimension_iff (ν ≫ p) 1).mpr hy) ((integer_delta_dimension_iff p 1).mpr hd)
    ν rfl (algebraMap X.functionField Y.functionField f) hne
  rw [norm_algebraMap_of_bijective hbij f] at he
  change push ν (ofCycle (principalDivisorCycle integerChowSituation (ν ≫ p)
    ((integer_delta_dimension_iff (ν ≫ p) 1).mpr hy)
    (algebraMap X.functionField Y.functionField f)).val) = _
  rw [← ofCycle_properPushforward integerChowSituation integer_dimension_zero (ν ≫ p) p ν rfl]
  exact congrArg (fun a ↦ ofCycle a.val) he

omit [IsIntegral X] in
theorem ofCycle_integerPrincipalPushforward [CompactSpace X]
    (V : X.IdealSheafData) [IsIntegral V.subscheme] (hv : topologicalKrullDim V.subscheme = 1)
    (g : (rationalFunctions V.subscheme)ˣ) :
    let := p.arithmetic_jacobson
    ofCycle (principalDivisorPushforward integerChowSituation p V inferInstance g) =
      push V.subschemeι (integerPrincipal (V.subschemeι ≫ p) hv
        ((rationalFunctionsEquivFunctionField V.subscheme).val g.val)) := by
  intro jac
  have := QuasiCompact.compactSpace_of_compactSpace V.subschemeι
  let c := V.subschemeι ≫ p
  let f := (rationalFunctionsEquivFunctionField V.subscheme).val g.val
  exact ofCycle_properPushforward integerChowSituation integer_dimension_zero c p V.subschemeι rfl
    (principalDivisorCycle integerChowSituation c ((integer_delta_dimension_iff c 1).mpr hv) f)

end AlgebraicGeometry.ZeroCycle
