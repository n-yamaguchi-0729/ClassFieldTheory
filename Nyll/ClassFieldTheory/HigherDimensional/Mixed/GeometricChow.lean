/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricPush
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ChowComparison

/-! # Kato–Saito classes for proper vertical schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (c : X ⟶ Spec (.of k)) [IsProper c]

/-- Kato–Saito's zero-cycle group and the arithmetic presentation agree
without choosing an embedding into a projective variety. -/
def verticalChowEquiv : Classes p ≃+ ChowZero c :=
  (geometricEquiv p c).toAddEquiv.trans (Wiesend.properEquiv c)

@[simp]
theorem verticalChowEquiv_cycles (a : ZeroCycle X) :
    verticalChowEquiv p c (cycles p a) = ChowZero.classOf c a := by
  change Wiesend.properEquiv c (geometricEquiv p c (cycles p a)) = _
  rw [geometricEquiv_cycles, Wiesend.properEquiv_cycles]

@[simp]
theorem verticalChowEquiv_symm_classOf (a : ZeroCycle X) :
    (verticalChowEquiv p c).symm (ChowZero.classOf c a) = cycles p a :=
  (verticalChowEquiv p c).symm_apply_eq.mpr (verticalChowEquiv_cycles p c a).symm

include c in
theorem cycles_surjective_of_proper_vertical :
    Function.Surjective (cycles p) := by
  intro a
  obtain ⟨b, hb⟩ := ChowZero.classOf_surjective c (verticalChowEquiv p c a)
  exact ⟨b, (verticalChowEquiv p c).injective ((verticalChowEquiv_cycles p c b).trans hb)⟩

theorem verticalChowEquiv_reciprocity [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X) (a : Classes p) :
    HigherDimensionalClassFieldTheory.reciprocity c z (verticalChowEquiv p c a) =
      reciprocity p z a :=
  (Wiesend.properEquiv_reciprocity c z (geometricEquiv p c a)).trans
    (geometricEquiv_reciprocity p c z a)

theorem verticalChowEquiv_symm_reciprocity [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X) (a : ChowZero c) :
    reciprocity p z ((verticalChowEquiv p c).symm a) =
      HigherDimensionalClassFieldTheory.reciprocity c z a := by
  rw [← verticalChowEquiv_reciprocity p c, AddEquiv.apply_symm_apply]

variable {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (d : Y ⟶ Spec (.of k)) [IsProper d] (f : X ⟶ Y) (hf : f ≫ d = c)

theorem verticalChowEquiv_mapClasses [IsProper f] (a : Classes p) :
    verticalChowEquiv q d (mapClasses p q f a) =
      ChowZero.push c d f hf (verticalChowEquiv p c a) := by
  have := q.arithmetic_jacobson
  obtain ⟨b, rfl⟩ := cycles_surjective_of_proper_vertical p c a
  rw [mapClasses_cycles, verticalChowEquiv_cycles, verticalChowEquiv_cycles, ChowZero.push_classOf]

theorem verticalChowEquiv_push [IsFinite f] (a : Classes p) :
    verticalChowEquiv q d (push p q f a) =
      ChowZero.push c d f hf (verticalChowEquiv p c a) := by
  change Wiesend.properEquiv d (geometricEquiv q d _) = _
  rw [geometricEquiv_push p c q d f hf, Wiesend.properEquiv_push]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
