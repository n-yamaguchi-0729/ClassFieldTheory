/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSymbols
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Grp.Basic

/-! # Functoriality of Milnor symbols on rings -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open CategoryTheory

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}

/-- A ring homomorphism acts entrywise on Milnor symbols. -/
def map (f : R →+* S) (n : ℕ) : K R n →+ K S n :=
  descend (fun a => symbol (Units.map f.toMonoidHom ∘ a))
    (fun a i x y => by
      rw [Function.comp_update, Function.comp_update, Function.comp_update, map_mul,
        symbol_mul])
    (fun a i j hij ha => symbol_steinberg _ i j hij <| by
      change f (a i) + f (a j) = 1
      rw [← map_add, ha, map_one])
    (fun a h => symbol_empty _ <| (map_zero f).symm.trans
      ((congrArg f h).trans (map_one f)))

theorem map_symbol (f : R →+* S) (a : Fin n → Rˣ) :
    map f n (symbol a) = symbol (Units.map f.toMonoidHom ∘ a) :=
  descend_symbol _ _ _ _ _

theorem map_id (R : Type u) [CommRing R] (n : ℕ) :
    map (RingHom.id R) n = AddMonoidHom.id _ := by
  apply hom_ext
  intro a
  rw [map_symbol]
  rfl

theorem map_comp (f : R →+* S) (g : S →+* T) (n : ℕ) :
    map (g.comp f) n = (map g n).comp (map f n) := by
  apply hom_ext
  intro a
  rw [AddMonoidHom.comp_apply, map_symbol, map_symbol, map_symbol]
  rfl

/-- Milnor K-theory in one degree as a functor on commutative rings. -/
def symbolsFunctor (n : ℕ) : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (K R n)
  map f := AddCommGrpCat.ofHom (map f.hom n)
  map_id R := AddCommGrpCat.hom_ext (map_id R n)
  map_comp f g := AddCommGrpCat.hom_ext (map_comp f.hom g.hom n)

/-- In the zero ring all Milnor groups vanish. -/
theorem subsingleton_of_subsingleton [Subsingleton R] (n : ℕ) : Subsingleton (K R n) := by
  have he : AddMonoidHom.id (K R n) = 0 :=
    hom_ext (fun a => symbol_empty _ (Subsingleton.elim _ _))
  exact subsingleton_of_forall_eq 0 (fun x => DFunLike.congr_fun he x)

end AlgebraicGeometry.RingMilnor
