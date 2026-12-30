/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Finite dimension of irreducible schemes locally of finite type over a field -/

public section

universe u

open CategoryTheory Algebra

namespace AlgebraicGeometry

/-- An irreducible scheme locally of finite type over a field has finite
Krull dimension, given by the transcendence degree at its generic point. -/
theorem exists_nat_topologicalKrullDim
    {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IrreducibleSpace X] [LocallyOfFiniteType p] :
    ∃ d : ℕ, topologicalKrullDim X = (d : WithBot ℕ∞) := by
  let η := genericPoint X
  let : Algebra k (X.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation η).hom.toAlgebra
  have : FinTrdeg k (X.residueField η) := residueField_finTrdeg k p η
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (X.residueField η))
  refine ⟨d, (topologicalKrullDim_eq_trdeg_residueField k X p η (genericPoint_spec X)).trans ?_⟩
  rw [hd, Cardinal.toENat_nat, WithBot.coe_natCast]

end AlgebraicGeometry
