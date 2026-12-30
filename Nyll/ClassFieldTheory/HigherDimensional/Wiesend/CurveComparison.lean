/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestComposition
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Compatibility

/-! # Comparison with the unrestricted idèle class group on a smooth curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k L : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "ι" => fromTest c c (𝟙 X) (Category.id_comp c)

private theorem fromSelf_cycles (a : ZeroCycle X) : ι (curveCycles c a) = cycles c a := by
  have := LocallyOfFiniteType.jacobsonSpace c
  rw [fromTest_cycles, ZeroCycle.push_id, AddMonoidHom.id_apply]

private theorem fromSelf_curve (C : ClosedCurve c) (a : CurveClasses C.base) :
    ι (curvePush C.base c C.inclusion C.inclusion_base a) = fromCurve c C a := by
  have he : (C.inclusion ≫ 𝟙 X) ≫ c = C.base := by rw [Category.comp_id, C.inclusion_base]
  rw [← AddMonoidHom.comp_apply, ← fromTest_comp C.base c c _ _ _ _ he]
  simp only [Category.comp_id,
    fromTest_inclusion]

/-- The inverse is constructed on the presentation. Only the right
inverse may use density, since the source has not yet been shown separated. -/
theorem exists_curveEquiv :
    ∃ e : Classes c ≃ₜ+ CurveClasses c, (∀ a, e (cycles c a) = curveCycles c a) ∧
      ∀ a, e.symm a = ι a := by
  have := LocallyOfFiniteType.jacobsonSpace c
  let g (C : ClosedCurve c) := curvePush C.base c C.inclusion C.inclusion_base
  have h (C : ClosedCurve c) (x : closedPoints C.normalized) :
      g C (curvePoint C.base x) = curveCycles c (centre c C x) := by
    rw [← curveCycles_point]
    exact curvePush_cycles C.base c C.inclusion C.inclusion_base _
  obtain ⟨φ, ⟨hφ, hd, hg⟩, _⟩ := existsUnique_lift c (curveCycles c) g
    (fun C ↦ continuous_curvePush C.base c C.inclusion C.inclusion_base) h
  have h₁ : (ι).comp φ = AddMonoidHom.id _ := by
    apply hom_ext c
    · intro d
      rw [AddMonoidHom.comp_apply, hd, fromSelf_cycles]
      rfl
    · intro C a
      rw [AddMonoidHom.comp_apply, hg]
      exact fromSelf_curve c C a
  have := totallyDisconnected_curveClasses c
  have h₂ : φ.comp ι = AddMonoidHom.id _ := by
    apply curve_hom_ext c (hφ.comp (continuous_fromTest _ _ _ _)) continuous_id
    intro a
    rw [AddMonoidHom.comp_apply, fromSelf_cycles, hd]
    rfl
  let e : Classes c ≃+ CurveClasses c :=
    { φ with
      invFun := ι
      left_inv := fun a ↦ DFunLike.congr_fun h₁ a
      right_inv := fun a ↦ DFunLike.congr_fun h₂ a }
  exact ⟨⟨e, hφ, continuous_fromTest _ _ _ _⟩, hd, fun _ ↦ rfl⟩

/-- On a smooth curve the Wiesend presentation has its original
full idèle class topology, including the local factors at infinity. -/
def curveEquiv : Classes c ≃ₜ+ CurveClasses c := (exists_curveEquiv c).choose

@[simp]
theorem curveEquiv_cycles (a : ZeroCycle X) :
    curveEquiv c (cycles c a) = curveCycles c a := (exists_curveEquiv c).choose_spec.1 a

theorem curveEquiv_symm (a : CurveClasses c) :
    (curveEquiv c).symm a = ι a := (exists_curveEquiv c).choose_spec.2 a

theorem curveEquiv_degree (a : Classes c) : curveDegree c (curveEquiv c a) = degree c a := by
  obtain ⟨a, rfl⟩ := (curveEquiv c).symm.surjective a
  rw [ContinuousAddEquiv.apply_symm_apply, curveEquiv_symm, degree_fromTest]

theorem curveEquiv_reciprocity (z : Spec (.of L) ⟶ X) (a : Classes c) :
    curveArtin c z (curveEquiv c a) = reciprocity c z a := by
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  refine congr_fun ((cycles_dense c).equalizer
    ((continuous_curveArtin c z).comp (curveEquiv c).continuous) (continuous_reciprocity c z) ?_) a
  funext d
  change curveArtin c z (curveEquiv c (cycles c d)) = reciprocity c z (cycles c d)
  rw [curveEquiv_cycles, curveArtin_curveCycles, reciprocity_cycles]

end HigherDimensionalClassFieldTheory.Wiesend
