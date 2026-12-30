module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Nyll.GaloisCohomology.Cyclic.IntegralTateCup
public import Nyll.GaloisCohomology.Cyclic.IntegralTateFixedCycles
public import Nyll.GaloisCohomology.Cyclic.IntegralTateSplitSequences
public import Nyll.GaloisCohomology.GroupTheory.TensorShiftExactness

/-!
# The cup product and connecting maps of split coefficient sequences

In the second variable, the original Tate connecting map satisfies the
signed cup formula for every sequence split on the underlying ℤ-modules.
The proof uses the retraction or the section to compare the given sequence
with the canonical coinduced or induced sequence.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped RepTensor TensorProduct

namespace IntegralGroupCohomology.Universe

variable {G : Type u} [Group G]

variable [Fintype G]

/-- Difference between the two routes around the boundary square. -/
private def discrepancy (A : Rep.{u} ℤ G) {S : ShortComplex (Rep.{u} ℤ G)}
    (hs : S.ShortExact) (ht : (S.map (Rep.diagonalTensorLeft A)).ShortExact)
    {p q r : ℤ} (h : p + q = r) (x : tate A p) (y : tate S.X₃ q) :
    tate (A ⊗ᵣ S.X₁) (r + 1) :=
  tateCup A S.X₁ p (q + 1) (r + 1) (by omega) x (tateδ hs q y) -
    p.negOnePow • (show tate (A ⊗ᵣ S.X₁) (r + 1) from
      tateδ ht r (tateCup A S.X₃ p q r h x y))

private theorem transportDiscrepancy (A : Rep.{u} ℤ G)
    {S D : ShortComplex (Rep.{u} ℤ G)} (f : S ⟶ D)
    (hs : S.ShortExact) (ht : (S.map (Rep.diagonalTensorLeft A)).ShortExact)
    (hd : D.ShortExact) (hu : (D.map (Rep.diagonalTensorLeft A)).ShortExact)
    {p q r : ℤ} (h : p + q = r) (x : tate A p) (y : tate S.X₃ q) :
    (Rep.diagonalTensorLeft A ⋙ tateFunctor G (r + 1)).map f.τ₁ (discrepancy A hs ht h x y) =
      discrepancy A hd hu h x ((tateFunctor G q).map f.τ₃ y) := by
  have cross : (tateFunctor G (q + 1)).map f.τ₁ (tateδ hs q y) =
      tateδ hd q ((tateFunctor G q).map f.τ₃ y) :=
    ConcreteCategory.congr_hom (tateδ_naturality hs hd f q) y
  let m := (tateFunctor G (r + 1)).map (𝟙 A ⊗ᵣₘ f.τ₁)
  have signed (z : tate (A ⊗ᵣ S.X₁) (r + 1)) :
      m (p.negOnePow • z) = p.negOnePow • m z := by
    simp only [Units.smul_def]
    exact m.hom.toAddMonoidHom.map_zsmul (p.negOnePow : ℤ) z
  change m (discrepancy A hs ht h x y) = _
  unfold discrepancy
  erw [map_sub, signed]
  apply congrArg₂ (· - ·)
  · have eq := tateCup_naturality (𝟙 A) f.τ₁ p (q + 1) (r + 1) (by omega) x (tateδ hs q y)
    simpa only [CategoryTheory.Functor.map_id, ModuleCat.id_apply, cross] using eq
  · apply congrArg (p.negOnePow • ·)
    refine (tateδ_tensor_naturality (𝟙 A) f ht hu r _).trans ?_
    have eq := tateCup_naturality (𝟙 A) f.τ₃ p q r h x y
    simp only [CategoryTheory.Functor.map_id, ModuleCat.id_apply] at eq
    exact congrArg (tateδ hu r) eq

/-- The cup rule in the second variable for a short exact coefficient sequence
with a splitting on the underlying modules. -/
theorem tateCup_connecting_right (A : Rep.{u} ℤ G) {S : ShortComplex (Rep.{u} ℤ G)}
    (hS : S.ShortExact)
    (split : (S.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting)
    {p q r : ℤ} (h : p + q = r) (x : tate A p) (y : tate S.X₃ q) :
    let hT := Rep.tensorLeft_shortExact_of_forget_splitting A split
    tateCup A S.X₁ p (q + 1) (r + 1) (by omega) x (tateδ hS q y) =
      p.negOnePow • tateδ hT r (tateCup A S.X₃ p q r h x y) := by
  intro hT
  suffices hz : discrepancy A hS hT h x y = 0 from sub_eq_zero.mp hz
  rcases le_or_gt 0 q with hq | hq
  · let f := compareToCoindShift hS split
    have eq := transportDiscrepancy A f hS hT (Rep.coindShiftSequence_shortExact S.X₁)
      (Rep.tensorLeft_coindShiftSequence_shortExact A S.X₁) h x y
    erw [show f.τ₁ = 𝟙 S.X₁ from rfl, CategoryTheory.Functor.map_id, ModuleCat.id_apply] at eq
    exact eq.trans (sub_eq_zero.mpr (tateCup_coindShift_connecting A S.X₁ hq h x _))
  · let f := compareFromIndShift hS split
    have eq := transportDiscrepancy A f (Rep.indShiftSequence_shortExact S.X₃)
      (Rep.tensorLeft_indShiftSequence_shortExact A S.X₃) hS hT h x y
    erw [show f.τ₃ = 𝟙 S.X₃ from rfl, CategoryTheory.Functor.map_id, ModuleCat.id_apply] at eq
    have vanishes : discrepancy A (Rep.indShiftSequence_shortExact S.X₃)
        (Rep.tensorLeft_indShiftSequence_shortExact A S.X₃) h x y = 0 :=
      sub_eq_zero.mpr (tateCup_indShift_connecting A S.X₃ hq h x y)
    erw [← eq, vanishes]
    exact ((Rep.diagonalTensorLeft A ⋙ tateFunctor G (r + 1)).map f.τ₁).hom.map_zero

/-- Cup with a class of degree zero commutes with the connecting map in the
left variable. It is the naturality square for the actual fixed coefficient. -/
theorem tateCupZeroRight_connecting_left (B : Rep.{u} ℤ G)
    {S : ShortComplex (Rep.{u} ℤ G)} (hS : S.ShortExact)
    (hT : (S.map (Rep.diagonalTensorRight B)).ShortExact) (p : ℤ)
    (x : tate S.X₃ p) (y : tate B 0) :
    tensorCupZeroRight S.X₁ B (p + 1) (tateδ hS p x) y =
      tateδ hT p (tensorCupZeroRight S.X₃ B p x y) := by
  obtain ⟨b, rfl⟩ := fixedClass_surjective B y
  rw [tensorCupZeroRight_fixedClass, tensorCupZeroRight_fixedClass]
  let i : 𝟭 (Rep.{u} ℤ G) ⟶ Rep.diagonalTensorRight B := {
    app := fun A => Rep.tensorInvariant A B b
    naturality := fun A C f => by
      apply Rep.hom_ext
      apply DFunLike.ext
      intro a
      change (f a ⊗ₜ[ℤ] (b : B)) = f.hom.toLinearMap.rTensor B (a ⊗ₜ[ℤ] (b : B))
      rw [LinearMap.rTensor_tmul]
      rfl }
  exact congrArg (fun m : tate S.X₃ p ⟶ tate (S.X₁ ⊗ᵣ B) (p + 1) => m x)
    (tateδ_naturality hS hT (S.mapNatTrans i) p)

end IntegralGroupCohomology.Universe
