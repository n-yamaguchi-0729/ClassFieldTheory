/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ClosedPoints
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.PrimeAsymptotic

/-! # Prime series of an open subscheme of a ring of integers -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open AlgebraicGeometry TopologicalSpace CategoryTheory ArithmeticDensity

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

include j in
/-- Removing finitely many primes does not change the leading coefficient. -/
theorem prime_asymptotic :
    PrimeAsymptotic (fun x : closedPoints X ↦ Nat.card (X.residueField x.val)) := by
  have h := (PrimeAsymptotic.integerRing K).cofinite (places K (Set.range j))
    (finite_missing_places K j)
  refine h.of_equiv (primeEquiv K j) (fun v ↦ ?_)
  rw [Ideal.absNorm_eq_natCard]
  exact Nat.card_congr (primeResidueEquiv K j v).toEquiv

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
