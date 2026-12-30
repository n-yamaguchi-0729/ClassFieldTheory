/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalCompactification
public import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion

/-! # Completing vertical curves in a proper arithmetic scheme

Base change to the ground field of the curve allows us to use the extension
property of its smooth completion. The boundary is the exact inverse image
of the arithmetic boundary, including for nonimmersive finite maps.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.Limits

attribute [local instance] IsVariety.toIsIntegral

variable {X T : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    {k : Type u} [Field k] [PerfectField k] (U : X.Opens)
    (c : T ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (f : T ⟶ U.toScheme) [IsFinite f]

include p in
/-- A smooth curve finite over an open of a proper arithmetic scheme has
a smooth proper completion with precisely the given open above it. -/
theorem exists_verticalCompactification [IsProper p] :
    ∃ (D : Scheme.{u}) (d : D ⟶ Spec (.of k)) (j : T ⟶ D) (g : D ⟶ X),
      IsCurve k d ∧ SmoothOfRelativeDimension 1 d ∧ IsProper d ∧
      ∃ _ : IsOpenImmersion j, j ≫ d = c ∧ j ≫ g = f ≫ U.ι ∧ g ⁻¹ᵁ U = j.opensRange ∧
      ∀ a : D ⟶ X, j ≫ a = f ≫ U.ι → a = g := by
  obtain ⟨D, d, j, _, _, _, _, hj, he⟩ := exists_smooth_curve_completion c
  let b := specULiftZIsTerminal.from (Spec (.of k))
  let t := pullback.lift (f ≫ U.ι) c (specULiftZIsTerminal.hom_ext ((f ≫ U.ι) ≫ p) (c ≫ b))
  obtain ⟨a, _, hja⟩ := he (pullback.snd p b) t (pullback.lift_snd _ _ _)
  let g := a ≫ pullback.fst p b
  have h : j ≫ g = f ≫ U.ι := by
    unfold g
    rw [← Category.assoc, hja]
    exact pullback.lift_fst _ _ _
  have : IsDominant j := ⟨j.opensRange.isOpen.dense (Set.range_nonempty j)⟩
  have : IsSeparated (g ≫ p) := by
    rw [specULiftZIsTerminal.hom_ext (g ≫ p) (d ≫ b)]
    infer_instance
  have := IsSeparated.of_comp g p
  exact ⟨D, d, j, g, inferInstance, inferInstance, inferInstance, inferInstance, hj, h,
    preimage_eq_of_finite_dense_open U j f g h, fun _ hm =>
      ext_of_isDominant_of_isSeparated p (specULiftZIsTerminal.hom_ext _ _) j (hm.trans h.symm)⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
