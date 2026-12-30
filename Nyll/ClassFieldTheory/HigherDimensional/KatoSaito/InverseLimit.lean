/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Classes
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Modulus
public import Nyll.ProCGroups.InverseSystems.CofinalityAndDensity

/-! # The Kato–Saito inverse limit

The indexing preorder is the dual of ideal inclusion. No finiteness or
surjectivity hypothesis enters the definition of the topological group. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable {X : Scheme.{u}}

variable (U : X.Opens) (d : ℕ)

/-- The projective system of discrete cohomology groups. -/
abbrev classSystem : InverseSystem.{u, u+1} (I := (Modulus U)ᵒᵈ) where
  X i := Classes (OrderDual.ofDual i).val d
  topologicalSpace _ := inferInstance
  map {_ _} h := transition h d
  continuous_map _ := continuous_of_discreteTopology
  map_id i := funext fun x => DFunLike.congr_fun (transition_id (OrderDual.ofDual i).val d) x
  map_comp {i j k} hij hjk :=
    funext fun x => DFunLike.congr_fun
      (transition_comp (I := (OrderDual.ofDual k).val) (J := (OrderDual.ofDual j).val)
        (L := (OrderDual.ofDual i).val) hjk hij d).symm x

instance : IsAddGroupSystem (classSystem U d) where
  map_zero {_ _} h := map_zero (transition h d)
  map_add {_ _} h := map_add (transition h d)
  map_neg {_ _} h := map_neg (transition h d)

/-- Kato–Saito's class group of `U` for the given compactification and
dimension. It carries the subspace topology of the product. -/
def classGroup := (classSystem U d).inverseLimit

instance : AddCommGroup (classGroup U d) :=
  instAddCommGroupAddInverseLimit (classSystem U d)

instance : TopologicalSpace (classGroup U d) :=
  inferInstanceAs (TopologicalSpace (classSystem U d).inverseLimit)

instance : IsTopologicalAddGroup (classGroup U d) :=
  instIsTopologicalAddGroupAddInverseLimit (classSystem U d)

instance : T2Space (classGroup U d) := (classSystem U d).t2Space_inverseLimit

instance : TotallyDisconnectedSpace (classGroup U d) :=
  (classSystem U d).totallyDisconnectedSpace_inverseLimit

/-- Once the groups at finite modulus are finite, the limit is compact. -/
theorem compact_classGroup (h : ∀ I : Modulus U, Finite (Classes I.val d)) :
    CompactSpace (classGroup U d) := by
  have (i : (Modulus U)ᵒᵈ) : Finite ((classSystem U d).X i) := h (OrderDual.ofDual i)
  exact (classSystem U d).instCompactSpaceInverseLimit

/-- Evaluation at a modulus. -/
def projection (I : Modulus U) : classGroup U d →+ Classes I.val d :=
  projectionAddHom (classSystem U d) (OrderDual.toDual I)

theorem continuous_projection (I : Modulus U) : Continuous (projection U d I) :=
  (classSystem U d).continuous_projection (OrderDual.toDual I)

theorem transition_projection {I J : Modulus U} (h : I ≤ J) (x : classGroup U d) :
    transition (I := I.val) (J := J.val) h d (projection U d I x) = projection U d J x :=
  (classSystem U d).projection_compatible x (OrderDual.toDual J) (OrderDual.toDual I) h

theorem classGroup_ext {x y : classGroup U d}
    (h : ∀ I : Modulus U, projection U d I x = projection U d I y) : x = y :=
  (classSystem U d).ext fun i => h (OrderDual.ofDual i)

end HigherDimensionalClassFieldTheory.KatoSaito
