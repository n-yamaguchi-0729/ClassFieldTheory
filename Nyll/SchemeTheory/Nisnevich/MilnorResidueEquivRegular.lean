/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorResidueEquiv

/-! # Transport of residues along regular or norm-compatible branches -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open IsLocalRing Stacks.Chow

namespace ResidueEquiv

variable {A B F E : Type u} [CommRing A] [CommRing B] [Field F] [Field E]
    [Algebra A F] [Algebra B E] (e : A ≃+* B) (f : F ≃+* E)
    (h : (algebraMap B E).comp e.toRingHom = f.toRingHom.comp (algebraMap A F))

variable [IsDomain A] [IsDomain B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsFractionRing A F] [IsFractionRing B E]
    (da : ringKrullDim A = 1) (db : ringKrullDim B = 1) {n : ℕ}

include h in
theorem oneDim_of_regular_or_natural (hn : IsDiscreteValuationRing A ∨ IsNormNatural.{u} n)
    (a : K F (n + 1)) :
    map (ResidueField.mapEquiv e).toRingHom n (oneDimResidue A F da n a) =
      oneDimResidue B E db n (map f.toRingHom (n + 1) a) := by
  rcases hn with hv | hn
  · have : IsDiscreteValuationRing B :=
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
    exact dvr e f h da db a
  exact oneDim e f h da db hn a

end ResidueEquiv

end AlgebraicGeometry.RingMilnor
