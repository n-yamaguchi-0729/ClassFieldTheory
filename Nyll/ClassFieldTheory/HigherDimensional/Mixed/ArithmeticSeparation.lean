/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticSplitting

/-! # Detecting arithmetic reciprocity by individual finite abelian covers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hX : IsRegular X)

include hX

/-- Testing against all abelian covers detects the identity component, with no
choice of a geometric point in the statement. -/
theorem mem_component_iff_forall_norm (a : Classes p) :
    a ∈ AddSubgroup.connectedComponentOfZero (Classes p) ↔
      ∀ (W : FiniteEtale X) [IsGalois W] [IsMulCommutative (Aut W)], a ∈ normSubgroup p W := by
  rw [component_eq_iInf, AddSubgroup.mem_iInf]
  constructor
  · intro ha W _ _
    have := connectedSpace_left_of_isConnected W
    exact ha ⟨normSubgroup p W, isOpen_normSubgroup p W⟩
  · intro ha H
    let z := X.algClosedPointHom (Classical.arbitrary X)
    obtain ⟨W, _, _, he, -⟩ := exists_abelian_cover p hX z H.toAddSubgroup H.isOpen
    rw [← he]
    exact ha W

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

/-- Two cycles have the same Artin image exactly when the difference is a norm
for each finite abelian cover. -/
theorem artin_eq_iff_forall_norm (a b : ZeroCycle X) :
    artin p z a = artin p z b ↔
      ∀ (W : FiniteEtale X) [IsGalois W] [IsMulCommutative (Aut W)],
        cycles p (a - b) ∈ normSubgroup p W :=
  ((arithmeticSequence_of_dominant p hX z).artin_eq_iff a b).trans
    (mem_component_iff_forall_norm p hX _)

/-- A closed point has trivial abelian Frobenius exactly when it lifts over
its own residue field to every finite abelian cover. -/
theorem frobenius_eq_one_iff_lifts (x : closedPoints X) :
    (let := p.arithmetic_finite_residueField x
     closedPointFrobenius z x = 1) ↔
      ∀ (W : FiniteEtale X) [IsGalois W] [IsMulCommutative (Aut W)],
        ∃ j : Spec (X.residueField x.val) ⟶ W.left, j ≫ W.hom = X.fromSpecResidueField x.val := by
  rw [(arithmeticSequence_of_dominant p hX z).frobenius_eq_one_iff x,
    mem_component_iff_forall_norm p hX]
  constructor
  · intro h W _ _
    exact (point_mem_normSubgroup_iff p hX W x).mp (h W)
  · intro h W _ _
    exact (point_mem_normSubgroup_iff p hX W x).mpr (h W)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
