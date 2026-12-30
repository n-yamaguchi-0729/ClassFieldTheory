/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.FiniteFieldClass
public import Nyll.EtaleFundamentalGroups.Frobenius.Density
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Interpolation of values of a Chow character along a morphism -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral U]
    {p : X ⟶ Spec (.of k)} [IsProper p] (χ : ChowZero p →+ T) (j : U ⟶ X)

/-- A character on the Chow group can be evaluated on a family of points by a
discrete character of the fundamental group. All base points are allowed. -/
def InterpolatesOn : Prop :=
  ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U),
    ∃ φ : π₁ᵉᵗ(z) →* M, @Continuous π₁ᵉᵗ(z) M _ ⊥ φ ∧
      ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
        IsFieldFrobenius z x g → (φ g).toAdd = χ (ChowZero.fieldPoint p (x ≫ j))

namespace InterpolatesOn

variable {χ j} {V : Scheme.{u}} [IsIntegral V]

/-- Evaluation is preserved by restriction to a parameter scheme. -/
theorem comp (h : InterpolatesOn χ j) (i : V ⟶ U) : InterpolatesOn χ (i ≫ j) := by
  intro Ω _ _ z
  let _ : TopologicalSpace T := ⊥
  obtain ⟨φ, hc, he⟩ := h (z ≫ i)
  refine ⟨φ.comp (fundamentalGroupHom i z).toMonoidHom,
    hc.comp (fundamentalGroupHom i z).continuous, ?_⟩
  intro E _ _ x g hg
  rw [← Category.assoc]
  exact he (hg.map i)

/-- Pull back the character by proper pushforward along a commuting square.
The ground fields of the two varieties may differ. -/
theorem intrinsicPush (h : InterpolatesOn χ j)
    {L : Type u} [Field L] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of L)) [IsProper q]
    (f : Y ⟶ X) [IsProper f] (i : V ⟶ U) (l : V ⟶ Y) (w : i ≫ j = l ≫ f) :
    InterpolatesOn (χ.comp (ChowZero.intrinsicPush q p f)) l := by
  intro Ω _ _ z
  obtain ⟨φ, hc, he⟩ := h.comp i z
  refine ⟨φ, hc, ?_⟩
  intro E _ _ x g hg
  rw [AddMonoidHom.comp_apply, ChowZero.intrinsicPush_fieldPoint, Category.assoc, ← w]
  exact he hg

end InterpolatesOn

end HigherDimensionalClassFieldTheory
