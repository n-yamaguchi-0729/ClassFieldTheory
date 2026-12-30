/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison
public import Mathlib.Algebra.Group.Shrink
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Sheafification.SmallEtaleCoefficientUniverse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.CurveCohomologyTheorem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstantConstructible
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.TorsionOfConstructible

/-! # Finiteness of characters of a proper geometric curve

Use finite-coefficient cohomology of proper curves and change the
coefficient universe before comparing with fundamental-group characters.
There is no restriction on the residue characteristic.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] smallEtaleHasExt
  Stacks.Cohomology.SiteModules.site_hasExt_addCommGrp

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

/-- Small-universe finite-coefficient cohomology of a proper scheme of
dimension at most one over an algebraically closed field is finite. -/
theorem finite_constantSheafH_of_isProper_curve (π : X ⟶ Spec (.of k)) [IsProper π]
    (hdim : topologicalKrullDim X ≤ 1) (A : AddCommGrpCat.{u}) [Finite A] (q : ℕ) :
    Finite (Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) q) := by
  let M := AddCommGrpCat.of (ULift.{u + 1} A)
  have : Finite M := inferInstanceAs (Finite (ULift.{u + 1} A))
  have := Scheme.hasSheafify_smallEtaleTopology.{u, u + 1} X
  have := Scheme.wEqualsLocallyBijective_smallEtaleTopology.{u, 0} X
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M
  obtain ⟨B, hX, hc⟩ := isConstructibleEtaleSheaf_constantSheaf X M
  have := SmallEtale.isRightAdjoint_smallEtalePushforward_addCommGrpCat.{u, 0} B
  have := SmallEtale.hasWeakSheafify_over_addCommGrpCat.{u, 0} B
  have h := curveStatements_of_torsionSheafProperty_max.{u + 1, 0, u} π hdim
    (curveStatementsConstantOnSmoothCurves_zmod k) F
    (Stacks.Torsion.torsionSheafProperty_constantSheaf X.smallEtaleTopology M)
  have : Finite (Sheaf.H.{u + 1} F q) := h.finite_of_isProper B hX inferInstance hc q
  let e := Scheme.smallEtaleConstantSheafHAddEquiv.{u, u + 1, 0, u} X
    (M₀ := A) (M := M) AddEquiv.ulift.symm q
  exact Finite.of_equiv _ e.symm.toEquiv

/-- A proper, connected geometric curve has finitely many continuous
characters with values in any prescribed finite discrete abelian group.
The coefficient group need not live in the same universe as the curve. -/
theorem finite_characters_of_isProper_curve [ConnectedSpace X] (π : X ⟶ Spec (.of k))
    [IsProper π] (hdim : topologicalKrullDim X ≤ 1) (x : GeometricPoint X)
    (A : Type*) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A] :
    Finite (Aut (FiniteEtale.fiber x.hom) →ₜ* A) := by
  let : Fintype A := Fintype.ofFinite _
  let : Small.{u} A := Small.mk' ((Fintype.equivFin A).trans Equiv.ulift.symm)
  let : Finite (Shrink.{u} A) := Finite.of_equiv A (equivShrink A)
  let : TopologicalSpace (Shrink.{u} A) := ⊥
  let M := AddCommGrpCat.of (Additive (Shrink.{u} A))
  have : Finite M := inferInstanceAs (Finite (Additive (Shrink.{u} A)))
  let : TopologicalSpace (Multiplicative M) := ⊥
  let : DiscreteTopology (Multiplicative M) := ⟨rfl⟩
  have := finite_constantSheafH_of_isProper_curve π hdim M 1
  have : Finite (Aut (FiniteEtale.fiber x.hom) →ₜ* Shrink.{u} A) :=
    Finite.of_equiv _ (finiteH1CharacterEquiv M x.hom).toEquiv
  let e : Shrink.{u} A ≃* A := Shrink.mulEquiv
  let r : A →ₜ* Shrink.{u} A := ⟨e.symm.toMonoidHom, continuous_of_discreteTopology⟩
  refine Finite.of_injective (fun χ ↦ r.comp χ) ?_
  intro χ ψ h
  exact ContinuousMonoidHom.ext fun g ↦ e.symm.injective (DFunLike.congr_fun h g)

end EtaleFundamentalGroups.Cohomology
