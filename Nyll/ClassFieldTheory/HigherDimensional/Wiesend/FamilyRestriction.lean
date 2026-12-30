/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CycleMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.EtaleTrivialization

/-! # Étale base change of characters of a family -/

public section

universe u v

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X S B : Scheme.{u}}
    {T : Type v} [AddCommGroup T]

/-- A trivializing neighbourhood over an étale neighbourhood is already
a trivializing neighbourhood over the original scheme. -/
theorem etaleTrivial_of_mapClasses
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : S ⟶ Spec (.of k)) [LocallyOfFiniteType q] [IsSeparated q]
    (i : S ⟶ X) [Etale i] (hi : i ≫ p = q) (θ : Classes p →+ T)
    (h : EtaleTrivial q (θ.comp (mapClasses q p i hi))) : EtaleTrivial p θ := by
  obtain ⟨Z, j, _, _, he⟩ := h
  refine ⟨Z, j ≫ i, inferInstance, inferInstance, ?_⟩
  intro F _ _ a
  rw [← Category.assoc, ← mapClasses_fieldClass q p i hi]
  exact he a

variable [TopologicalSpace T] (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (θ : Classes (f ≫ r) →+ T) (hθ : Continuous θ)
    (b : B ⟶ S) [Etale b] [IsSeparated (b ≫ r)]
    (j : B ⟶ X) (hj : j ≫ f = b)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ B),
      θ (fieldClass (f ≫ r) (w ≫ j)) = 0)

include hj hσ hθ in
/-- Pull the character back to a family with a marked section, given by
a multisection on which the original character vanishes. -/
theorem exists_section_restriction :
    let g := Limits.pullback.fst b f
    let p := g ≫ b ≫ r
    ∃ (s : B ⟶ Limits.pullback b f) (ψ : Classes p →+ T),
      s ≫ g = 𝟙 B ∧ Continuous ψ ∧ (∀ a, ∃ c, ψ a = θ c) ∧
      (∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ B),
        ψ (fieldClass p (w ≫ s)) = 0) ∧
      (EtaleTrivial p ψ → EtaleTrivial (f ≫ r) θ) := by
  intro g p
  let i := Limits.pullback.snd b f
  have hi : i ≫ f ≫ r = p := by
    unfold p g i
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
  let s := Limits.pullback.lift (𝟙 _) j ((Category.id_comp b).trans hj.symm)
  have hs : s ≫ i = j := Limits.pullback.lift_snd _ _ _
  let u := mapClasses p (f ≫ r) i hi
  have hc := continuous_mapClasses p (f ≫ r) i hi
  refine ⟨s, θ.comp u, Limits.pullback.lift_fst _ _ _,
    ?_, fun a => ⟨u a, rfl⟩, ?_, etaleTrivial_of_mapClasses _ _ _ _ θ⟩
  · exact hθ.comp hc
  unfold u
  intro F _ _ w
  rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc, hs]
  exact hσ w

end HigherDimensionalClassFieldTheory.Wiesend
