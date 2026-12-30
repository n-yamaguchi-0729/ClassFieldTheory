/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.UnitSymbols

/-! # Generic unit of a relative Milnor section on a nonempty open -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open AlgebraicGeometry AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}}

open RingMilnor MilnorSupport

/-- A section of the objectwise sheaf as a unit in the ring of an open. -/
def unitOpenEquiv (V : X.Opens) :
    (unitSheaf X).obj.obj (op (testObj V)) ≃+ Additive (Γ(X, V) : Type u)ˣ :=
  (unitSections (testObj V)).trans
    (Units.mapEquiv V.topIso.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

theorem unitOpenEquiv_symbol (V : X.Opens) (a : RingMilnor.K Γ(X, V) 1) :
    unitOpenEquiv V
      ((unitSymbolIso X).hom.hom.app (op (testObj V)) (milnorOpenSection V 1 a)) =
      unitsEquiv _ a := by
  rw [unitOpenEquiv, AddEquiv.trans_apply, unitSymbolIso_openSection]
  exact (Units.mapEquiv V.topIso.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive.apply_symm_apply _

variable (I : X.IdealSheafData) (V : X.Opens)

/-- An ordinary unit obtained by evaluating the one-symbol. -/
def regularUnit :
    (relativeMilnor I 1).obj.obj (op (testObj V)) →+ Additive (Γ(X, V) : Type u)ˣ :=
  (unitOpenEquiv V).toAddMonoidHom.comp ((milnorToRegular I).hom.app (op (testObj V))).hom

theorem milnorOpenSection_regularUnit (c : (relativeMilnor I 1).obj.obj (op (testObj V))) :
    (kernel.ι (reduce (symbolsFunctor 1) I)).hom.app (op (testObj V)) c =
      milnorOpenSection V 1 ((unitsEquiv _).symm (regularUnit I V c)) := by
  apply (AddCommGrpCat.mono_iff_injective
    ((unitSymbolIso X).hom.hom.app (op (testObj V)))).mp inferInstance
  apply (unitOpenEquiv V).injective
  change unitOpenEquiv V
    (((kernel.ι (reduce (symbolsFunctor 1) I)) ≫ (unitSymbolIso X).hom).hom.app _ c) =
    unitOpenEquiv V ((unitSymbolIso X).hom.hom.app _ _)
  rw [unitOpenEquiv_symbol, AddEquiv.apply_symm_apply, ← milnorToRegular_eq]
  rfl

variable [IsIntegral X]

theorem milnorGenericRelativeEquiv_unit (hi : genericPoint X ∉ I.support)
    (hv : genericPoint X ∈ V) (c : (relativeMilnor I 1).obj.obj (op (testObj V))) :
    unitsEquiv X.functionField (milnorGenericRelativeEquiv I hi 1
        (genericSection (relativeMilnor I 1) V hv c)) =
      (Units.map (X.presheaf.germ V (genericPoint X) hv).hom.toMonoidHom).toAdditive
        (regularUnit I V c) := by
  rw [milnorGenericRelativeEquiv_section hi hv c _ (milnorOpenSection_regularUnit I V c)]
  let f := (X.presheaf.germ V (genericPoint X) hv).hom
  let a := (unitsEquiv Γ(X, V)).symm (regularUnit I V c)
  exact (DFunLike.congr_fun (map_toUnits f) a).trans
    (congrArg (Units.map f.toMonoidHom).toAdditive ((unitsEquiv _).apply_symm_apply _))

end HigherDimensionalClassFieldTheory.KatoSaito
