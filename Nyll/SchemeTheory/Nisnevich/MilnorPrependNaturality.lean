/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorPrepend

/-! # Naturality of multiplication by a Milnor one-symbol -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

theorem map_prepend {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
    {n : ℕ} (x : Rˣ) (z : K R n) :
    map g (n + 1) (prepend x z) =
      prepend (Units.map g.toMonoidHom x) (map g n z) := by
  have e : (map g (n + 1)).comp (prepend x) =
      (prepend (Units.map g.toMonoidHom x)).comp (map g n) := by
    apply hom_ext
    intro a
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, prepend_symbol, map_symbol,
      Fin.comp_cons, map_symbol, prepend_symbol]
  exact DFunLike.congr_fun e z

end AlgebraicGeometry.RingMilnor
