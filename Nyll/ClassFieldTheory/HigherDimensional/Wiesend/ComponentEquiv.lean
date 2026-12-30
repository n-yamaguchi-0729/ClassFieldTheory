/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ComponentSequence

/-! # Degree-zero reciprocity on the separated Wiesend group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}}

section Groups

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (z : Spec (.of Ω) ⟶ X)

/-- The Wiesend group modulo its connected component. -/
abbrev SeparatedClasses := Classes p ⧸ AddSubgroup.connectedComponentOfZero (Classes p)

/-- The quotient of the degree-zero subgroup by its own connected component. -/
abbrev DegreeZeroClasses :=
  (degree p).ker ⧸ AddSubgroup.connectedComponentOfZero (AddMonoidHom.ker (degree p))

/-- The geometric part of the abelian fundamental group, with its subspace topology.
We use additive notation to compare it directly with cycle classes. -/
abbrev GeometricKernel :=
  (MonoidHom.toAdditiveLeft (profiniteDegree p z).toMonoidHom).ker

/-- The separated class of a degree-zero cycle. -/
def degreeZeroClass (d : ZeroCycle X) (hd : ZeroCycle.degree p d = 0) :
    DegreeZeroClasses p :=
  QuotientAddGroup.mk (⟨cycles p d, (degree_cycles p d).trans hd⟩ : (degree p).ker)

/-- A difference of two closed points of equal degree. -/
def pointDifference (x y : closedPoints X) (hxy : p.residueDegree x.val = p.residueDegree y.val) :
    DegreeZeroClasses p :=
  degreeZeroClass p (ZeroCycle.point x - ZeroCycle.point y) (by
    rw [map_sub, ZeroCycle.degree_point, ZeroCycle.degree_point, hxy, sub_self])

end Groups

variable [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p] {z : Spec (.of Ω) ⟶ X}

@[simp]
theorem reciprocityZero_val (x : (degree p).ker) :
    (reciprocityZero p z x).val = reciprocity p z x.val := rfl

namespace ComponentSequence

variable (h : ComponentSequence p z)

/-- The topological isomorphism in Kerz–Schmidt 8.2 in degree zero. -/
def degreeZeroEquiv : DegreeZeroClasses p ≃ₜ+ GeometricKernel p z :=
  h.degreeZero.choose

@[simp]
theorem degreeZeroEquiv_mk (x : (degree p).ker) :
    h.degreeZeroEquiv (QuotientAddGroup.mk x) = reciprocityZero p z x :=
  h.degreeZero.choose_spec x

@[simp]
theorem degreeZeroEquiv_symm_reciprocityZero (x : (degree p).ker) :
    h.degreeZeroEquiv.symm (reciprocityZero p z x) = QuotientAddGroup.mk x :=
  h.degreeZeroEquiv.symm_apply_eq.mpr (h.degreeZeroEquiv_mk x).symm

@[simp]
theorem degreeZeroEquiv_degreeZeroClass (d : ZeroCycle X) (hd : ZeroCycle.degree p d = 0) :
    (h.degreeZeroEquiv (degreeZeroClass p d hd)).val = artin p z d := by
  rw [degreeZeroClass, h.degreeZeroEquiv_mk, reciprocityZero_val]
  exact reciprocity_cycles p z d

theorem degreeZeroEquiv_pointDifference (x y : closedPoints X)
    (hxy : p.residueDegree x.val = p.residueDegree y.val) :
    let := p.finite_residueField_of_closed x
    let := p.finite_residueField_of_closed y
    (h.degreeZeroEquiv (pointDifference p x y hxy)).val =
      Additive.ofMul (closedPointFrobenius z x) - Additive.ofMul (closedPointFrobenius z y) := by
  intros
  rw [pointDifference, h.degreeZeroEquiv_degreeZeroClass, map_sub, artin_point, artin_point]

theorem degreeZeroEquiv_symm_eq_class_iff (g : GeometricKernel p z)
    (d : ZeroCycle X) (hd : ZeroCycle.degree p d = 0) :
    h.degreeZeroEquiv.symm g = degreeZeroClass p d hd ↔ g.val = artin p z d := by
  rw [ContinuousAddEquiv.symm_apply_eq, ← Subtype.val_inj, h.degreeZeroEquiv_degreeZeroClass]

include h in
theorem reciprocityZero_surjective : Function.Surjective (reciprocityZero p z) := by
  intro g
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ (h.degreeZeroEquiv.symm g)
  exact ⟨x, (h.degreeZeroEquiv_mk x).symm.trans
    (h.degreeZeroEquiv.eq_symm_apply.mp hx)⟩

include h in
theorem reciprocityZero_ker :
    (reciprocityZero p z).ker = AddSubgroup.connectedComponentOfZero (degree p).ker := by
  rw [← h.component, ← h.kernel]
  exact AddSubgroup.ext fun x => ⟨fun hx => congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx),
    fun hx => Subtype.ext hx⟩

end ComponentSequence

end HigherDimensionalClassFieldTheory.Wiesend
