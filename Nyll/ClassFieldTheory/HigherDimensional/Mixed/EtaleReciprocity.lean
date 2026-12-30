/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.EtaleDescent
public import Nyll.SchemeTheory.Morphisms.ArithmeticInversion

/-! # Arithmetic reciprocity after changes of base -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {S B X : Scheme.{u}} (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r]

/-- The induction hypothesis for all integral affine étale neighbours
of a base. These neighbours need not be surjective over it. -/
def EtaleReciprocity : Prop :=
  ∀ {D : Scheme.{u}} [IsIntegral D] [IsAffine D] (t : D ⟶ S) [Etale t]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ D),
      ArithmeticSequence (t ≫ r) z

theorem EtaleReciprocity.change (h : EtaleReciprocity r) (b : B ⟶ S) [Etale b] :
    EtaleReciprocity (b ≫ r) := by
  intro D _ _ t _ Ω _ _ z
  simpa only [Category.assoc] using h (t ≫ b) z

theorem EtaleReciprocity.base [IsIntegral S] [IsAffine S] (h : EtaleReciprocity r)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ S) :
    ArithmeticSequence r z := by
  simpa only [Category.id_comp] using h (𝟙 _) z

variable [IsSeparated r] [QuasiCompact r]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] (θ : Classes p →+ T)

theorem EtaleTrivial.of_map (e : S ⟶ X) [Etale e]
    (h : EtaleTrivial r (θ.comp (mapClasses r p e))) : EtaleTrivial p θ := by
  obtain ⟨D, a, _, _, ha⟩ := h
  refine ⟨D, a ≫ e, inferInstance, inferInstance, ?_⟩
  intro F _ _ w
  rw [← Category.assoc, ← mapClasses_fieldClass r p e (w ≫ a)]
  exact ha w

variable [TopologicalSpace T] [DiscreteTopology T]

/-- A section character is killed on an integral affine étale base,
chosen at the same time to make a prescribed integer invertible. -/
theorem ArithmeticSequence.exists_trivial_base [IsIntegral S] [IsNormal S] [IsDominant r]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {z : Spec (.of Ω) ⟶ S}
    (h : ArithmeticSequence r z) (s : S ⟶ X) [LocallyOfFiniteType s]
    (hθ : Continuous θ) {n : ℕ} (hn : n ≠ 0) :
    ∃ (D : Scheme.{u}) (t : D ⟶ S),
      IsIntegral D ∧ IsAffine D ∧ Etale t ∧ IsUnit (n : Γ(D, ⊤)) ∧
      ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ D),
        θ (fieldClass p (w ≫ t ≫ s)) = 0 := by
  have hi := h.interpolates (θ.comp (mapClasses r p s))
    (hθ.comp (continuous_mapClasses _ _ _))
  obtain ⟨Y, a, _, _, ha⟩ := hi.etaleTrivial r
  have : IsDominant a := ⟨a.isOpenMap.isOpen_range.dense (Set.range_nonempty a)⟩
  obtain ⟨U, hm, hu, ht⟩ := (a ≫ r).exists_affine_inverting hn
  have : Nonempty U.toScheme := ⟨⟨_, hm⟩⟩
  refine ⟨_, U.ι ≫ a, isIntegral_of_isOpenImmersion U.ι, hu, inferInstance, ht, ?_⟩
  intro F _ _ w
  have he := ha (w ≫ U.ι)
  simpa only [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc] using he

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
