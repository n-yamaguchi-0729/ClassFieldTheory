/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceWiesend

/-! # Reciprocity on the Milnor cohomology of a proper arithmetic surface -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ)))

local notation "W" => (⊤ : X.Opens)

variable [IsProper p] [IsDominant p]

variable (hd : topologicalKrullDim X = 2) [IsNoetherian X] [IsNormal X] (hX : IsRegular X)
    [JacobsonSpace X]

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

local notation "q" => QuotientAddGroup.mk' (realInertia z)

/-- The proper surface comparison, with real places split on the Galois side. -/
def fullReciprocity : classGroup W 2 ≃ₜ+ RealSplitAbelian z := by
  have := finite_fullClassGroup p hd hX
  let e := (fullChowEquiv p hd hX).trans (Mixed.arithmeticChowEquiv p hX z)
  have : Finite (RealSplitAbelian z) := Finite.of_surjective _ e.surjective
  exact ⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

theorem fullReciprocity_cycle (a : ZeroCycle X) :
    fullReciprocity p hd hX z (fullCycle p hd hX a) = q (Mixed.artin p z a) := by
  change Mixed.arithmeticChowEquiv p hX z (fullChowEquiv p hd hX (fullCycle p hd hX a)) = _
  rw [fullChowEquiv_cycle, Mixed.arithmeticChowEquiv_apply, Mixed.chowReciprocity_classOf]

theorem fullReciprocity_symm_artin (a : ZeroCycle X) :
    (fullReciprocity p hd hX z).symm (q (Mixed.artin p z a)) = fullCycle p hd hX a :=
  (fullReciprocity p hd hX z).symm_apply_eq.mpr (fullReciprocity_cycle p hd hX z a).symm

theorem fullReciprocity_symm_frobenius (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    (fullReciprocity p hd hX z).symm (q (Additive.ofMul (closedPointFrobenius z x))) =
      fullCycle p hd hX (ZeroCycle.point x) := by
  intro hx
  change (fullChowEquiv p hd hX).symm ((Mixed.arithmeticChowEquiv p hX z).symm _) = _
  rw [Mixed.arithmeticChowEquiv_symm_frobenius, fullChowEquiv_symm_classOf]

/-- Passing through the Wiesend quotient commutes with Artin reciprocity. -/
theorem fullReciprocity_symm_reciprocity (a : Mixed.Classes p) :
    (fullReciprocity p hd hX z).symm (q (Mixed.reciprocity p z a)) =
      (fullWiesendEquiv p hd hX).symm (QuotientAddGroup.mk a) := by
  change (fullChowEquiv p hd hX).symm ((Mixed.arithmeticChowEquiv p hX z).symm _) = _
  rw [Mixed.arithmeticChowEquiv_symm_reciprocity]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
