/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.GenericUnit
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDifferential

/-! # Lifting a generic scalar to a punctured curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open AlgebraicGeometry AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}}

open EtaleFundamentalGroups

variable [IsIntegral X] {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    [IsDominant p] [IsPreimmersion p]

open MilnorSupport

variable (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

/-- The symbol of a scalar in the chosen presentation of the function field. -/
def symbolOfScalar : Additive Kˣ ≃+ RingMilnor.K X.functionField 1 :=
  (Units.mapEquiv (genericFieldSourceRingEquiv p).toMulEquiv).toAdditive.symm.trans
    (RingMilnor.unitsEquiv X.functionField).symm

theorem milnorToRational_of_generic {V : X.Opens} (hv : genericPoint X ∈ V)
    (c : (relativeMilnor I 1).obj.obj (op (testObj V))) (a : Additive Kˣ)
    (h : genericSection (relativeMilnor I 1) V hv c =
      (milnorGenericRelativeEquiv I hi 1).symm (symbolOfScalar p a)) :
    (milnorToRational p I).hom.app (op (testObj V)) c =
      rationalSection p (testObj V) a := by
  let e := (Units.mapEquiv (genericFieldSourceRingEquiv p).toMulEquiv).toAdditive
  have t := milnorGenericRelativeEquiv_unit I V hi hv c
  rw [h, AddEquiv.apply_symm_apply, symbolOfScalar, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply] at t
  have he : e ((Units.map (X.presheaf.germ V (genericPoint X) hv).hom.toMonoidHom).toAdditive
      (regularUnit I V c)) = a := (e.symm_apply_eq.mp t).symm
  exact (unitOpenEquiv_generic p V hv ((milnorToRegular I).hom.app _ c)).trans
    (congrArg (rationalSection p (testObj V)) he)

variable [NoetherianSpace X] (hd : height (genericPoint X) = 1)

include hd in
theorem exists_punctured_scalar (x : closedPoints X) (a : Additive Kˣ) :
    ∃ (R : Finset (closedPoints X)) (_ : x ∈ R) (h : genericPoint X ∈ punctured R)
      (c : (relativeMilnor I 1).obj.obj (op (testObj (punctured R)))),
      genericSection (relativeMilnor I 1) (punctured R) h c =
        (milnorGenericRelativeEquiv I hi 1).symm (symbolOfScalar p a) ∧
      (milnorToRational p I).hom.app _ c = rationalSection p (testObj (punctured R)) a := by
  classical
  obtain ⟨U, hu, s, hs⟩ :=
    exists_genericSection ((milnorGenericRelativeEquiv I hi 1).symm (symbolOfScalar p a))
  obtain ⟨T, ht⟩ := (genericOne hd).exists_punctured_subset hu
  let R := insert x T
  have i : punctured R ≤ U := by
    intro y hy
    rcases ht (punctured_antitone (Finset.subset_insert x T) hy) with h | h
    · exact h
    exact ((mem_awayPoint _ _).mp h (genericPoint_specializes y)).elim
  have h : genericPoint X ∈ punctured R := (genericOne hd).mem_punctured R
  have he := (genericSection_res h i s).trans hs
  exact ⟨R, Finset.mem_insert_self _ _, h, _, he, milnorToRational_of_generic p I hi h _ a he⟩

end HigherDimensionalClassFieldTheory.KatoSaito
