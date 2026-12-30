/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalUnits
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyRestriction

/-! # Étale changes of the base of an open curve family -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X S A B : Scheme.{u}}
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    (b : B ⟶ S) [Etale b] [IsSeparated (b ≫ r)] [QuasiCompact (b ≫ r)]
    (s : B ⟶ A) (hs : s ≫ j ≫ f = b)

include hs in
omit [Smooth r] [IsSeparated r] [QuasiCompact r] [IsProper f] [SmoothOfRelativeDimension 1 f]
  [IsOpenImmersion j] [QuasiCompact j] [Etale b] [IsSeparated (b ≫ r)] [QuasiCompact (b ≫ r)] in
/-- The lifted section depends only on the multisection. -/
theorem exists_lifted_open_section :
    ∃ t : B ⟶ pullback j (pullback.snd b f),
      t ≫ pullback.snd j (pullback.snd b f) ≫ pullback.fst b f = 𝟙 _ ∧
      t ≫ pullback.fst j (pullback.snd b f) = s := by
  let i := pullback.snd b f
  let l := pullback.snd j i
  let u := pullback.lift (𝟙 B) (s ≫ j) (f := b) (g := f)
    (by rw [Category.id_comp, Category.assoc, hs])
  let t := pullback.lift s u (f := j) (g := i) (pullback.lift_snd _ _ _).symm
  refine ⟨t, ?_, pullback.lift_fst _ _ _⟩
  have ht : t ≫ l = u := pullback.lift_snd _ _ _
  rw [← Category.assoc, ht]
  exact pullback.lift_fst _ _ _

include hs hθ in
/-- A multisection in the open becomes an actual section on the base
change. The character remains unramified on vertical curves whenever
it was so before base change. -/
theorem exists_open_section_restriction
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ B),
      θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0) :
    let g := pullback.fst b f
    let l := pullback.snd j (pullback.snd b f)
    let p := l ≫ g ≫ b ≫ r
    ∃ (t : B ⟶ pullback j (pullback.snd b f)) (ψ : Classes p →+ T),
      t ≫ l ≫ g = 𝟙 _ ∧ Continuous ψ ∧ (∀ a, ∃ c, ψ a = θ c) ∧
      (∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ B),
        ψ (fieldClass p (w ≫ t)) = 0) ∧
      (VerticalUnits (j ≫ f ≫ r) θ (j ≫ f) → VerticalUnits p ψ (l ≫ g)) ∧
      (EtaleTrivial p ψ → EtaleTrivial (j ≫ f ≫ r) θ) := by
  intro g l p
  let i := pullback.snd b f
  let e := pullback.fst j i
  have he : e ≫ j ≫ f = (l ≫ g) ≫ b := by
    rw [← Category.assoc, pullback.condition, Category.assoc,
      ← pullback.condition, Category.assoc]
  have hp : e ≫ j ≫ f ≫ r = p := by
    rw [← Category.assoc j, ← Category.assoc, he, Category.assoc, Category.assoc]
  obtain ⟨t, ht', ht⟩ := exists_lifted_open_section f j b s hs
  let m := mapClasses p (j ≫ f ≫ r) e hp
  refine ⟨t, θ.comp m, ht', hθ.comp (continuous_mapClasses _ _ _ _), fun a => ⟨m a, rfl⟩,
    ?_, fun h => h.comp _ _ hθ _ _ _ _ _ he, etaleTrivial_of_mapClasses _ _ _ _ θ⟩
  intro F _ _ w
  unfold m
  rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc, ht]
  exact hσ w

end HigherDimensionalClassFieldTheory.Wiesend
