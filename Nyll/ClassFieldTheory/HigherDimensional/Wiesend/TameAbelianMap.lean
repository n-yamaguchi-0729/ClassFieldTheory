/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MapReciprocity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGenericPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGeometricHom

/-! # Change of variety for the tame abelianized fundamental group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k L Ω : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    [Field Ω] [IsSepClosed Ω] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p)
    (x : Spec (.of L) ⟶ X) (y : Spec (.of Ω) ⟶ Y)

local notation "π" => abelianFundamentalGroupHom x f y
local notation "H" => AddSubgroup.toSubgroup' (wildMonodromy p x)
local notation "J" => AddSubgroup.toSubgroup' (wildMonodromy q y)

include hf in
theorem wildMonodromy_le_comap :
    H ≤ (J).comap (π).toMonoidHom := by
  intro a ha
  change Additive.ofMul a ∈ wildMonodromy p x at ha
  change π a ∈ J
  rw [wildMonodromy_eq] at ha
  refine closure_minimal
    (t := (π) ⁻¹' (J : Set (TopologicalAbelianization π₁ᵉᵗ(y)))) ?_
    ((isClosed_wildMonodromy q y).preimage (π).continuous) ha
  rintro _ ⟨b, hb, rfl⟩
  change Additive.ofMul (π (reciprocity p x b).toMul) ∈ wildMonodromy q y
  rw [reciprocity_mapClasses p q f hf, wildMonodromy_eq]
  exact AddSubgroup.le_topologicalClosure _
    ⟨_, wildSubgroup_le_comap_mapClasses p q f hf hb, rfl⟩

/-- The homomorphism of tame abelianized fundamental groups. -/
def tameAbelianMap (hf : f ≫ q = p) : TameAbelian p x →ₜ* TameAbelian q y where
  toMonoidHom := QuotientGroup.map H J (π).toMonoidHom (wildMonodromy_le_comap p q f hf x y)
  continuous_toFun := continuous_coinduced_dom.2 (QuotientGroup.continuous_mk.comp (π).continuous)

local notation "τ" => tameAbelianMap p q f x y hf

include hf

@[simp]
theorem tameAbelianMap_toTame (a : TopologicalAbelianization π₁ᵉᵗ(x)) :
    τ (toTame p x a) = toTame q y (π a) := rfl

@[simp]
theorem tameAbelianMap_reciprocity (a : TameClasses p) :
    τ (tameReciprocity p x a).toMul = (tameReciprocity q y (tameMap p q f hf a)).toMul := by
  obtain ⟨b, rfl⟩ := surjective_tameQuotient p a
  exact congrArg (toTame q y) (reciprocity_mapClasses p q f hf x y b)

theorem tameProfiniteDegree_map (a : TameAbelian p x) :
    tameProfiniteDegree q y (τ a) = tameProfiniteDegree p x a := by
  obtain ⟨b, rfl⟩ := surjective_toTame p x a
  let := Fintype.ofFinite k
  exact congrArg (residueAbsoluteDegreeIn k (AlgebraicClosure k))
    (abelianArithmetic_map p x q y f hf b)

theorem surjective_tameAbelianMap [IsNormal Y] [IsOpenImmersion f] :
    Function.Surjective τ := by
  have := IsNormalIntegral.of_stalks Y (IsNormal.stalk_normal (X := Y))
  have := f.isDominant_of_isOpenImmersion
  have : QuasiCompact (f ≫ q) := by rw [hf]; infer_instance
  have := QuasiCompact.of_comp f q
  intro b
  obtain ⟨a, rfl⟩ := surjective_toTame q y b
  obtain ⟨t, rfl⟩ := abelianFundamentalGroupHom_surjective_of_preimmersion x y f a
  exact ⟨toTame p x t, rfl⟩

end HigherDimensionalClassFieldTheory.Wiesend
