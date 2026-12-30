/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.QuarticSurface.Normal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataOpen

/-! # A normal integral affine surface with a rational vertex -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open Algebra.QuarticSurface

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface

attribute [local instance] Algebra.QuarticSurface.isDomain

/-- The surface `x⁴ + (z² + y²)² + y⁵ = 0` over the prime field of order three. -/
abbrev surface : Scheme.{0} := Spec (.of Coord)

/-- Structure map to the spectrum of the integers. -/
def base : surface ⟶ Spec (.of (ULift.{0} ℤ)) := specULiftZIsTerminal.from _

theorem finiteType : LocallyOfFiniteType base := by
  have : Module.Finite ℤ (ZMod 3) := Module.Finite.of_finite
  have : Algebra.FiniteType ℤ (ZMod 3) := inferInstance
  have hp : Algebra.FiniteType ℤ Plane := inferInstance
  have : Module.Finite Plane Coord := monic_equation.finite_adjoinRoot
  exact (locallyOfFiniteType_integer_spec_iff base).mpr (Algebra.FiniteType.trans hp inferInstance)

theorem normal : IsNormal surface := by
  have := Algebra.QuarticSurface.isIntegrallyClosed
  exact isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed Coord)

/-- Evaluation of the coordinates at the origin. -/
def evalZero : Coord →+* ZMod 3 :=
  point (RingHom.id _) 0 0 0 (by decide)

theorem evalZero_x : evalZero x = 0 := point_x _ _ _ _ _
theorem evalZero_y : evalZero y = 0 := point_y _ _ _ _ _
theorem evalZero_z : evalZero z = 0 := point_z _ _ _ _ _

/-- The rational point with all coordinates zero. -/
def origin : Spec (.of (ZMod 3)) ⟶ surface := Spec.map (CommRingCat.ofHom evalZero)

/-- The underlying closed point. -/
def vertex : surface := origin (genericPoint _)

theorem closed_vertex : IsClosed ({vertex} : Set surface) := by
  have := Mixed.isFinite_fieldPoint base origin
  unfold vertex
  rw [← Set.image_singleton]
  exact origin.isClosedMap _ isClosed_singleton

theorem mem_vertex (a : Coord) : a ∈ vertex.asIdeal ↔ evalZero a = 0 := by
  change evalZero a ∈ (genericPoint (Spec (.of (ZMod 3)))).asIdeal ↔ _
  rw [genericPoint_eq_bot_of_affine]
  rfl

/-- The dense open on which the covering datum is split. -/
def punctured : surface.Opens := ⟨{vertex}ᶜ, closed_vertex.isOpen_compl⟩

theorem generic_mem_punctured : genericPoint surface ∈ punctured := by
  change genericPoint surface ≠ vertex
  intro he
  have hy := (mem_vertex y).mpr evalZero_y
  rw [← he, genericPoint_eq_bot_of_affine] at hy
  exact nonZeroDivisors.ne_zero y_regular hy

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface
