/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalModel
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassDensity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Reciprocity

/-! # The two presentations agree over any finite field, before separation -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c] [IsSeparated c]

/-- Both theories index their curve summands by exactly the same closed
integral subschemes, and use the same normalization. -/
def geometricIndex : ClosedCurve p ≃ Wiesend.ClosedCurve c where
  toFun C := ⟨C.ideal, { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := C.dimension }⟩
  invFun C := ⟨C.ideal, inferInstance,
    IsCurve.topologicalKrullDim_eq_one (f := C.structureMap),
    inferInstanceAs (LocallyOfFiniteType (C.ideal.subschemeι ≫ p))⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation "ι" => geometricIndex p c

/-- A comparison on each vertical summand, independent of which
arithmetic curve model is chosen. -/
def summandEquiv (C : ClosedCurve p) : C.model.Group ≃ₜ+ CurveClasses (ι C).base := by
  let m : CurveModel (ι C).normalized := C.model
  exact (m.geometricEquiv (ι C).base).symm

theorem summandEquiv_cycles (C : ClosedCurve p) (a : ZeroCycle C.normalized) :
    summandEquiv p c C (C.model.cycles a) = curveCycles (ι C).base a :=
  CurveModel.geometricEquiv_symm_cycles (T := (ι C).normalized) C.model (ι C).base a

theorem summandEquiv_symm_cycles (C : Wiesend.ClosedCurve c) (a : ZeroCycle C.normalized) :
    (summandEquiv p c ((ι).symm C)).symm (curveCycles C.base a) = ((ι).symm C).model.cycles a :=
  CurveModel.geometricEquiv_cycles (T := C.normalized) ((ι).symm C).model C.base a

/-- The equivalence is imposed on every local summand. Density alone
would not determine a map to the non-Hausdorff quotient. -/
theorem exists_geometricEquiv :
    ∃ e : Classes p ≃ₜ+ Wiesend.Classes c,
      (∀ a, e (cycles p a) = Wiesend.cycles c a) ∧
      ∀ C a, e (fromCurve p C a) = Wiesend.fromCurve c (ι C) (summandEquiv p c C a) := by
  have := LocallyOfFiniteType.jacobsonSpace c
  let t (C : ClosedCurve p) :=
    (Wiesend.fromCurve c (ι C)).comp (summandEquiv p c C).toAddEquiv.toAddMonoidHom
  have ht (C : ClosedCurve p) : Continuous (t C) :=
    (Wiesend.continuous_fromCurve c _).comp (summandEquiv p c C).continuous
  have htc (C : ClosedCurve p) (x : closedPoints C.normalized) :
      t C (branch p C x) = Wiesend.cycles c (centre p C x) := by
    change Wiesend.fromCurve c _ (summandEquiv p c C (C.model.cycles (ZeroCycle.point x))) = _
    rw [summandEquiv_cycles]
    exact Wiesend.fromCurve_cycles c (ι C) (ZeroCycle.point x)
  obtain ⟨f, ⟨hf, hfa, hft⟩, -⟩ := existsUnique_lift p (Wiesend.cycles c) t ht htc
  let u (C : Wiesend.ClosedCurve c) := (fromCurve p ((ι).symm C)).comp
    (summandEquiv p c ((ι).symm C)).symm.toAddEquiv.toAddMonoidHom
  have hu (C : Wiesend.ClosedCurve c) : Continuous (u C) :=
    (continuous_fromCurve p _).comp (summandEquiv p c ((ι).symm C)).symm.continuous
  have huc (C : Wiesend.ClosedCurve c) (x : closedPoints C.normalized) :
      u C (curvePoint C.base x) = cycles p (Wiesend.centre c C x) := by
    rw [← curveCycles_point]
    change fromCurve p _ ((summandEquiv p c ((ι).symm C)).symm (curveCycles C.base _)) = _
    rw [summandEquiv_symm_cycles]
    exact fromCurve_cycles p ((ι).symm C) (ZeroCycle.point x)
  obtain ⟨g, ⟨hg, hga, hgu⟩, -⟩ := Wiesend.existsUnique_lift c (cycles p) u hu huc
  have h₁ : g.comp f = AddMonoidHom.id _ := by
    apply hom_ext p
    · intro a
      rw [AddMonoidHom.comp_apply, hfa, hga, AddMonoidHom.id_apply]
    intro C a
    rw [AddMonoidHom.comp_apply, hft]
    change g (Wiesend.fromCurve c (ι C) (summandEquiv p c C a)) = _
    rw [hgu]
    exact congrArg (fromCurve p C) ((summandEquiv p c C).symm_apply_apply a)
  have h₂ : f.comp g = AddMonoidHom.id _ := by
    apply Wiesend.hom_ext c
    · intro a
      rw [AddMonoidHom.comp_apply, hga, hfa, AddMonoidHom.id_apply]
    intro C a
    rw [AddMonoidHom.comp_apply, hgu]
    let D := (ι).symm C
    change f (fromCurve p D ((summandEquiv p c D).symm a)) = _
    rw [hft]
    exact congrArg (Wiesend.fromCurve c C) ((summandEquiv p c D).apply_symm_apply a)
  let e : Classes p ≃+ Wiesend.Classes c :=
    { f with
      invFun := g
      left_inv := fun x ↦ DFunLike.congr_fun h₁ x
      right_inv := fun y ↦ DFunLike.congr_fun h₂ y }
  exact ⟨⟨e, hf, hg⟩, hfa, hft⟩


/-- Absolute arithmetic classes on a finite-field scheme are the same
topological group as the geometric classes over any finite field of definition. -/
def geometricEquiv : Classes p ≃ₜ+ Wiesend.Classes c := (exists_geometricEquiv p c).choose

@[simp]
theorem geometricEquiv_cycles (a : ZeroCycle X) :
    geometricEquiv p c (cycles p a) = Wiesend.cycles c a :=
  (exists_geometricEquiv p c).choose_spec.1 a

@[simp]
theorem geometricEquiv_symm_cycles (a : ZeroCycle X) :
    (geometricEquiv p c).symm (Wiesend.cycles c a) = cycles p a :=
  (geometricEquiv p c).symm_apply_eq.mpr (geometricEquiv_cycles p c a).symm

theorem geometricEquiv_fromCurve (C : ClosedCurve p) (a : C.model.Group) :
    geometricEquiv p c (fromCurve p C a) =
      Wiesend.fromCurve c (ι C) (summandEquiv p c C a) :=
  (exists_geometricEquiv p c).choose_spec.2 C a

theorem geometricEquiv_reciprocity [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X) (a : Classes p) :
    Wiesend.reciprocity c z (geometricEquiv p c a) = reciprocity p z a := by
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  have he := (cycles_dense p).equalizer
    ((Wiesend.continuous_reciprocity c z).comp (geometricEquiv p c).continuous)
    (continuous_reciprocity p z)
  apply congr_fun (he ?_) a
  funext b
  change Wiesend.reciprocity c z (geometricEquiv p c (cycles p b)) = reciprocity p z (cycles p b)
  rw [geometricEquiv_cycles, Wiesend.reciprocity_cycles, reciprocity_cycles, artin_geometric p z c]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
