/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameAbelianMap

/-! # Functoriality of the relative abelian quotient under finite maps -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k L Ω : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    [Field Ω] [IsSepClosed Ω] {X Y R : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [IsFinite f] (hf : f ≫ q = p)
    (g : X ⟶ R) (h : Y ⟶ R) (hg : f ≫ h = g)
    (x : Spec (.of L) ⟶ X) (y : Spec (.of Ω) ⟶ Y)

local notation "π" => abelianFundamentalGroupHom x f y
local notation "H" => AddSubgroup.toSubgroup' (relativeMonodromy p g x)
local notation "J" => AddSubgroup.toSubgroup' (relativeMonodromy q h y)

include hf hg in
theorem relativeMonodromy_le_comap :
    H ≤ (J).comap (π).toMonoidHom := by
  intro a ha
  change Additive.ofMul a ∈ relativeMonodromy p g x at ha
  change π a ∈ J
  rw [relativeMonodromy_eq] at ha
  refine closure_minimal
    (t := (π) ⁻¹' (J : Set (TopologicalAbelianization π₁ᵉᵗ(y)))) ?_
    ((isClosed_relativeMonodromy q h y).preimage (π).continuous) ha
  rintro _ ⟨b, hb, rfl⟩
  change Additive.ofMul (π (reciprocity p x b).toMul) ∈ relativeMonodromy q h y
  rw [reciprocity_push p q f hf, relativeMonodromy_eq]
  exact AddSubgroup.le_topologicalClosure _
    ⟨_, relativeWild_le_comap_push p g q h f hf hg hb, rfl⟩

/-- The homomorphism of relatively tame abelianized fundamental groups. -/
def relativeAbelianMap (hf : f ≫ q = p) (hg : f ≫ h = g) :
    RelativeAbelian p g x →ₜ* RelativeAbelian q h y where
  toMonoidHom := QuotientGroup.map H J (π).toMonoidHom
    (relativeMonodromy_le_comap p q f hf g h hg x y)
  continuous_toFun := continuous_coinduced_dom.2 (QuotientGroup.continuous_mk.comp (π).continuous)

local notation "τ" => relativeAbelianMap p q f g h x y hf hg

include hf hg

@[simp]
theorem relativeAbelianMap_toRelative (a : TopologicalAbelianization π₁ᵉᵗ(x)) :
    τ (toRelative p g x a) = toRelative q h y (π a) := rfl

@[simp]
theorem relativeAbelianMap_reciprocity (a : RelativeClasses p g) :
    τ (relativeReciprocity p g x a).toMul =
      (relativeReciprocity q h y (relativePush p g q h f hf hg a)).toMul := by
  obtain ⟨b, rfl⟩ := surjective_relativeQuotient p g a
  exact congrArg (toRelative q h y) (reciprocity_push p q f hf x y b)

theorem range_relativeAbelianMap :
    Set.range τ = Set.range ((toRelative q h y).comp π) := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := surjective_toRelative p g x a
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨toRelative p g x a, rfl⟩

end HigherDimensionalClassFieldTheory.Wiesend
