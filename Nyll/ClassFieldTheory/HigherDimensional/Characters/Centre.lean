/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.OpenInterpolation
public import Nyll.ProCGroups.Abelian.PrimaryCharacters

/-! # Evaluation of a character above a fixed closed point -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} [IsProper p] {χ : ChowZero p →+ T}

/-- A finite field point mapping to a prescribed centre contributes a multiple
of its closed point class. This holds over all finite residue extensions. -/
theorem zero_of_fieldPoint_over {x : closedPoints X}
    (hx : χ (ChowZero.classOf p (ZeroCycle.point x)) = 0)
    {E : Type u} [Field E] [Finite E] (y : Spec (.of E) ⟶ X)
    (hy : ∀ a, y a = x.val) : χ (ChowZero.fieldPoint p y) = 0 := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ChowZero.isFinite_fieldPoint p y
  let a : closedPoints (Spec (.of E)) :=
    ⟨IsLocalRing.closedPoint E, IsLocalRing.isClosed_singleton_closedPoint E⟩
  have he : y.onClosedPoints a = x := Subtype.ext (hy a.val)
  change χ (ChowZero.classOf p (ZeroCycle.push y (ZeroCycle.point a))) = 0
  rw [ZeroCycle.push_point, he, map_nsmul, map_nsmul, hx, smul_zero]

/-- A primary character remains primary on pulling it back by proper pushforward. -/
theorem primary_intrinsicPush {ℓ : ℕ} (hχ : IsPrimaryCharacter ℓ χ)
    {L : Type u} [Field L] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of L)) [IsProper q]
    (f : Y ⟶ X) [IsProper f] :
    IsPrimaryCharacter ℓ (χ.comp (ChowZero.intrinsicPush q p f)) :=
  fun b ↦ hχ (ChowZero.intrinsicPush q p f b)

end HigherDimensionalClassFieldTheory
