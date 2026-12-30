/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCurveRelations
public import Nyll.SchemeTheory.Nisnevich.MilnorCurveMoving
public import Nyll.SchemeTheory.Nisnevich.MilnorPrincipalUnits

/-! # Generation and relations for an arbitrary dense open of a normal curve

The open may omit more points than the modulus. At such points the
condition on a rational function is precisely that it is a unit.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}

open MilnorSupport RingMilnor Order

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hd : height (genericPoint X) = 1)
    (hU : genericPoint X ∈ U) (I : Modulus U)

include hU in
theorem curveInteriorCycle_surjective [X.IsSeparated] :
    Function.Surjective (interiorCycle (curvePointDegree hd) I) := by
  have hi := (isModulus_iff U _).mp I.property _ hU
  apply (curveInteriorCycle_surjective_iff hd I hi).mpr
  intro b
  obtain ⟨S, hS⟩ := exists_punctured U (by
    intro x hx
    exact isClosed_of_strict_specialization hd.le (genericPoint_specializes x)
      (fun he => hx (he ▸ hU)))
  obtain ⟨f, hf⟩ := exists_curveRelativeDifferential hd I.val hi
    (fun x : S => x.val) Subtype.val_injective 0 (fun x => b x.val)
  refine ⟨f, fun y hy => hf ⟨y, ?_⟩⟩
  by_contra h
  exact hy (hS ▸ (closedPoint_mem_punctured S y).mpr h)

include hU in
theorem curveInteriorCycle_eq_zero_iff_principal (a : ZeroCycle U.toScheme) :
    interiorCycle (curvePointDegree hd) I a = 0 ↔
    ∃ f : X.functionFieldˣ,
      (∀ y : closedPoints X, y.val ∉ U → f ∈ DVR.principal X.functionField
        (I.val.stalkIdeal y.val)) ∧
      ∀ x : closedPoints U.toScheme,
        let := dvr_closedPoint hd (U.ι.onClosedPoints x)
        intEquiv _ (stalkResidue (U.ι.onClosedPoints x).val 0
          ((unitsEquiv X.functionField).symm (Additive.ofMul f))) = a x := by
  have hi := (isModulus_iff U _).mp I.property _ hU
  rw [curveInteriorCycle_principal_iff hd I hi]
  have ht (y : closedPoints X) (b : K X.functionField 1) :
      curveRelativeDifferential hd hi 1 b y = 0 ↔
        (unitsEquiv X.functionField b).toMul ∈ DVR.principal X.functionField
          (I.val.stalkIdeal y.val) := by
    rw [← curveRelativeComponent_apply hd I.val hi, ← AddMonoidHom.mem_ker,
      curveRelativeComponent_ker hd I.val hi y (Nat.succ_pos 0),
      mem_fractionCongruence_one_iff]
  constructor
  · rintro ⟨b, hb, he⟩
    refine ⟨(unitsEquiv X.functionField b).toMul, fun y hy => (ht y b).mp (hb y hy), ?_⟩
    intro x dvr
    have e : (unitsEquiv X.functionField).symm
        (Additive.ofMul (unitsEquiv X.functionField b).toMul) = b :=
      AddEquiv.symm_apply_apply _ _
    rw [e]
    exact he x
  rintro ⟨f, hf, he⟩
  refine ⟨(unitsEquiv X.functionField).symm (Additive.ofMul f), fun y hy => ?_, he⟩
  rw [ht, AddEquiv.apply_symm_apply]
  exact hf y hy

end HigherDimensionalClassFieldTheory.KatoSaito
