/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.JacobsonSpace
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-! # Closed points on a common integral curve -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [IrreducibleSpace X]
    (p : X ⟶ Spec (.of k))

/-- Distinct closed points of an irreducible scheme of finite type over a field
lie on a single irreducible curve, even over a finite ground field. -/
theorem exists_irreducibleClosed_curve_through [LocallyOfFiniteType p] [QuasiCompact p]
    (x y : closedPoints X) (hne : x ≠ y) :
    ∃ Z : IrreducibleCloseds X, topologicalKrullDim (Z : Set X) = 1 ∧
      x.val ∈ Z ∧ y.val ∈ Z := by
  let W : IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  exact Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem p W
    (p := x.val) (q := y.val) (Set.mem_univ _) (Set.mem_univ _) x.property y.property
    (fun e ↦ hne (Subtype.ext e))

omit [IrreducibleSpace X] in
/-- An irreducible closed curve gives a proper integral curve through every
pair of closed points on it, using the reduced induced scheme structure. -/
theorem exists_curve_of_irreducibleClosed [IsProper p]
    (x y : closedPoints X)
    (Z : IrreducibleCloseds X) (hdim : topologicalKrullDim (Z : Set X) = 1)
    (hx : x.val ∈ Z) (hy : y.val ∈ Z) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X) (_ : IsClosedImmersion i) (_ : IsCurve k (i ≫ p))
      (_ : IsProper (i ≫ p)) (x' y' : closedPoints Y), i x'.val = x.val ∧ i y'.val = y.val := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z, Z.isClosed⟩ : Closeds X)
  have : IsIntegral I.subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨Subtype.irreducibleSpace Z.isIrreducible,
        Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _⟩
  have hc : IsCurve k (I.subschemeι ≫ p) :=
    { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := hdim }
  have lift (a : closedPoints X) (ha : a.val ∈ Z) :
      ∃ b : closedPoints I.subscheme, I.subschemeι b.val = a.val := by
    let b : I.subscheme := ⟨a.val, ha⟩
    have hb : b ∈ closedPoints I.subscheme := by
      rw [← I.subschemeι.isClosedEmbedding.preimage_closedPoints]
      exact a.property
    exact ⟨⟨b, hb⟩, rfl⟩
  obtain ⟨x', hx'⟩ := lift x hx
  obtain ⟨y', hy'⟩ := lift y hy
  exact ⟨I.subscheme, I.subschemeι, inferInstance, hc, inferInstance, x', y', hx', hy'⟩

/-- On a proper irreducible scheme, the curve through two distinct closed points
can be taken proper over the original field, with both points lifted along
the closed immersion. -/
theorem exists_curve_through_closedPoints [IsProper p]
    (x y : closedPoints X) (hne : x ≠ y) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X) (_ : IsClosedImmersion i) (_ : IsCurve k (i ≫ p))
      (_ : IsProper (i ≫ p)) (x' y' : closedPoints Y), i x'.val = x.val ∧ i y'.val = y.val := by
  obtain ⟨Z, hd, hx, hy⟩ := exists_irreducibleClosed_curve_through p x y hne
  exact exists_curve_of_irreducibleClosed p x y Z hd hx hy

end AlgebraicGeometry
