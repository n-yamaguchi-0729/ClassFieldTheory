/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Modulus

/-! # The directed indexing order for inverse systems of moduli -/

@[expose] public section

universe u

open AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable {X : Scheme.{u}} {U : X.Opens}

/-- The empty boundary is an index, including when the open is empty. -/
scoped instance nonemptyDual : Nonempty (Modulus U)ᵒᵈ :=
  ⟨OrderDual.toDual (trivialModulus U)⟩

/-- Products of ideals give upper bounds in the opposite order. -/
scoped instance directedDual : IsDirectedOrder (Modulus U)ᵒᵈ := ⟨directed_moduli U⟩

end HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex
