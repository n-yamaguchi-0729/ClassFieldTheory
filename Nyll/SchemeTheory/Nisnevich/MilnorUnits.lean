/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFunctor
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup

/-! # Milnor K-theory in degree one is the group of units -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open CategoryTheory

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Evaluation on one-symbols without a nontriviality assumption. -/
def toUnits : K R 1 →+ Additive Rˣ :=
  descend (fun a => Additive.ofMul (a 0)) (fun a i x y => by
    rw [Subsingleton.elim i 0, Function.update_self, Function.update_self, Function.update_self]
    rfl) (fun _ i j h _ => False.elim (h (Subsingleton.elim i j))) (fun a h => by
      have : Subsingleton R := subsingleton_of_zero_eq_one h
      exact Subsingleton.elim _ _)

theorem single_mul (x y : Rˣ) :
    symbol (n := 1) (fun _ => x * y) =
      symbol (fun _ => x) + symbol (fun _ => y) := by
  have he (u : Rˣ) : Function.update (fun _ : Fin 1 => 1) 0 u = fun _ => u := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  simpa only [he] using symbol_mul (fun _ : Fin 1 => 1) 0 x y

/-- A unit gives a one-symbol. -/
def ofUnits : Additive Rˣ →+ K R 1 where
  toFun a := symbol (fun _ => a.toMul)
  map_zero' := by
    have h := single_mul (1 : Rˣ) 1
    rw [one_mul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  map_add' x y := single_mul x.toMul y.toMul

theorem toUnits_symbol (a : Fin 1 → Rˣ) : toUnits (symbol a) = Additive.ofMul (a 0) :=
  descend_symbol _ _ _ _ _

/-- Both directions of the comparison in degree one. -/
def unitsEquiv (R : Type u) [CommRing R] : K R 1 ≃+ Additive Rˣ where
  toFun := toUnits
  invFun := ofUnits
  map_add' := map_add _
  right_inv _ := toUnits_symbol _
  left_inv x := by
    have h : ofUnits.comp (toUnits (R := R)) = AddMonoidHom.id _ := by
      apply hom_ext
      intro a
      rw [AddMonoidHom.comp_apply, toUnits_symbol]
      change symbol (fun _ => a 0) = symbol a
      exact congrArg symbol (funext fun i => congrArg a (Subsingleton.elim _ i))
    exact DFunLike.congr_fun h x

theorem map_toUnits (f : R →+* S) :
    toUnits.comp (map f 1) = (Units.map f.toMonoidHom).toAdditive.comp toUnits := by
  apply hom_ext
  intro a
  rw [AddMonoidHom.comp_apply, map_symbol, toUnits_symbol,
    AddMonoidHom.comp_apply, toUnits_symbol]
  rfl

/-- The isomorphism from Milnor one-symbols to units is natural even for
maps into nilpotent thickenings. -/
def unitsIso : symbolsFunctor.{u} 1 ≅ forget₂ CommRingCat CommMonCat ⋙
    CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor :=
  NatIso.ofComponents (fun R => by exact (unitsEquiv R).toAddCommGrpIso)
    (fun f => by exact AddCommGrpCat.hom_ext (map_toUnits f.hom))

end AlgebraicGeometry.RingMilnor
