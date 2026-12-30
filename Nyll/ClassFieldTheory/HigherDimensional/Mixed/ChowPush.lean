/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.KatoSaito
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RealSplitMap

/-! # Proper functoriality of arithmetic Kato–Saito reciprocity -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper p]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (f : X ⟶ Y) [IsProper f] (h : f ≫ q = p)
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of L) ⟶ Y)

/-- The proper pushforward of cycles corresponds to the actual map
of étale groups modulo the closed subgroups of real inertia. -/
theorem chowReciprocity_push (a : IntegerChowZero p) :
    chowReciprocity q y (IntegerChowZero.push p q f h a) =
      realSplitMap z f y (chowReciprocity p z a) := by
  obtain ⟨b, rfl⟩ := toChowZero_surjective p a
  rw [← toChowZero_mapClasses, chowReciprocity_toChowZero, chowReciprocity_toChowZero,
    realSplitMap_mk, reciprocity_mapClasses p q f z y b]
  rfl

theorem arithmeticChowEquiv_symm_map [IsDominant p] [IsDominant q]
    (hX : IsRegular X) (hY : IsRegular Y) (a : RealSplitAbelian z) :
    (arithmeticChowEquiv q hY y).symm (realSplitMap z f y a) =
      IntegerChowZero.push p q f h ((arithmeticChowEquiv p hX z).symm a) := by
  rw [AddEquiv.symm_apply_eq, arithmeticChowEquiv_apply, chowReciprocity_push p q f h z y,
    ← arithmeticChowEquiv_apply p hX, AddEquiv.apply_symm_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
