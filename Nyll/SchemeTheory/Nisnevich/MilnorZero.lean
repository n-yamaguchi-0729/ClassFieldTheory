/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFunctor
public import Mathlib.Algebra.Module.NatInt

/-! # The degree-zero Milnor group of a nonzero ring -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

variable {R S : Type u} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S]

/-- The augmentation sending the empty symbol to one. -/
def degreeZero : K R 0 →+ ℤ :=
  descend (fun _ => 1) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ h => (zero_ne_one h).elim)

theorem degreeZero_symbol (a : Fin 0 → Rˣ) : degreeZero (symbol a) = 1 :=
  descend_symbol _ _ _ _ _

/-- The empty symbol freely generates the degree-zero Milnor group. -/
def intEquiv (R : Type u) [CommRing R] [Nontrivial R] : K R 0 ≃+ ℤ where
  toFun := degreeZero
  invFun m := m • symbol (fun _ => (1 : Rˣ))
  map_add' := map_add _
  right_inv m := by
    rw [map_zsmul, degreeZero_symbol, zsmul_eq_mul, mul_one, Int.cast_id]
  left_inv x := by
    let g : ℤ →+ K R 0 := zmultiplesHom _ (symbol (fun _ => (1 : Rˣ)))
    have h : g.comp degreeZero = AddMonoidHom.id _ := by
      apply hom_ext
      intro a
      rw [AddMonoidHom.comp_apply, degreeZero_symbol, AddMonoidHom.id_apply]
      change (1 : ℤ) • symbol _ = _
      rw [one_smul]
      exact congrArg symbol (funext fun i => Fin.elim0 i)
    exact DFunLike.congr_fun h x

theorem intEquiv_symbol (a : Fin 0 → Rˣ) : intEquiv R (symbol a) = 1 :=
  degreeZero_symbol a

theorem map_degreeZero (f : R →+* S) :
    degreeZero.comp (map f 0) = degreeZero := by
  apply hom_ext
  intro a
  rw [AddMonoidHom.comp_apply, map_symbol, degreeZero_symbol, degreeZero_symbol]

end AlgebraicGeometry.RingMilnor
