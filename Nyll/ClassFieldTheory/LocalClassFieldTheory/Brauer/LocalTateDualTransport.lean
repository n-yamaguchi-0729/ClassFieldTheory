/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTateOpenPairings

/-! # Dual transport along an embedded extension -/

@[expose] public section

open scoped ValuativeRel
open CategoryTheory ContinuousCohomology LocalFieldTheory TopRep

noncomputable section

namespace ClassFieldTheory.Brauer

attribute [local instance] separableAbsoluteGalois_locallyCompact

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ+)

local notation "Γabs" => Gal(SeparableClosure K/K)
local notation "Mu" => separableMuTopRep K n
local notation "D" A:arg => discreteLinearDual (R := ℤ) (G := Γabs) A Mu
variable (A : TopRep.{u} ℤ Gal(SeparableClosure K/K)) [DiscreteTopology A]

/-- Transport a discrete linear dual along the same subgroup action and coefficient map. -/
def dualAfterRestriction {G J H : Type u} [Group G] [Group J] [Group H]
    [TopologicalSpace J] [TopologicalSpace H] (e : H ≃ₜ* J) (s : J →* G)
    (A N : TopRep.{u} ℤ G) (M : TopRep.{u} ℤ H)
    (μ : TopRep.res e.symm.toMonoidHom M ⟶ TopRep.res s N) :
    TopRep.res e.symm.toMonoidHom
        (discreteLinearDual (TopRep.res e.toMonoidHom (TopRep.res s A)) M) ⟶
      TopRep.res s (discreteLinearDual A N) := by
  let V := TopRep.res e.toMonoidHom (TopRep.res s A)
  let W := discreteLinearDual V M
  let Z := discreteLinearDual A N
  let X := TopRep.res e.symm.toMonoidHom W
  let Y := TopRep.res s Z
  let : Module ℤ X := X.hV2
  let : Module ℤ Y := Y.hV2
  let : Module ℤ A := A.hV2
  let : Module ℤ M := M.hV2
  let : Module ℤ N := N.hV2
  let μ₀ : M →ₗ[ℤ] N := μ.hom.toContinuousLinearMap.toLinearMap
  let f := LinearMap.llcomp (σ₁₂ := RingHom.id ℤ) (σ₂₃ := RingHom.id ℤ)
    (σ₁₃ := RingHom.id ℤ) ℤ A M N μ₀
  exact ConcreteCategory.ofHom (C := TopRep.{u} ℤ J) (X := X) (Y := Y)
    { toLinearMap := f
      cont := continuous_of_discreteTopology
      isIntertwining' := fun σ => by
        apply ContinuousLinearMap.ext
        intro l
        change discreteLinearDualMap A N (f (W.ρ (e.symm σ) l)) =
          discreteLinearDualMap A N (Z.ρ (s σ) (f l))
        apply LinearMap.ext
        intro a
        have hs : e ((e.symm σ)⁻¹) = σ⁻¹ := by rw [map_inv, e.apply_symm_apply]
        let l₀ := discreteLinearDualMap V M l
        change μ (M.ρ (e.symm σ) (l₀ (A.ρ (s (e ((e.symm σ)⁻¹))) a))) =
          N.ρ (s σ) (μ (l₀ (A.ρ ((s σ)⁻¹) a)))
        rw [hs, map_inv]
        exact TopRep.hom_comm_apply μ σ _ }

section Embedded

/-- The algebra structure inherited from the ambient algebraic closure. -/
@[reducible] noncomputable local instance canonicalSeparableClosureAlgebra
    (F : Type u) [Field F] : Algebra F (SeparableClosure F) :=
  IntermediateField.algebra' (separableClosure F (AlgebraicClosure F))

attribute [local instance] stageSeparableClosureAlgebra

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
variable (j : SeparableClosure K ≃ₐ[E] SeparableClosure E)

local notation "S" => stageOpenFixingSubgroup K E
local notation "I" => OpenSubgroup.toSubgroup S
local notation "e" => embeddedAbsoluteRestrictionEquiv K E j
local notation "RS" X => TopRep.res (Subgroup.subtype I) X

/-- The original coefficients over the embedded field carry the restricted action. -/
abbrev embeddedTateCoefficients : TopRep.{u} ℤ Gal(SeparableClosure E/E) :=
  TopRep.res (e).toMonoidHom (RS A)

local notation "V" => embeddedTateCoefficients K A E j
local notation "MuE" => separableMuTopRep E n
local notation "DE" =>
  discreteLinearDual (G := Gal(SeparableClosure E/E)) (V) (MuE)

local instance embeddedTateCoefficients_discrete : DiscreteTopology V :=
  inferInstanceAs (DiscreteTopology A)

/-- The dual transport is actual postcomposition with the bijective Kummer
coefficient map on the same original linear maps. -/
def embeddedTateDualTransport :=
  dualAfterRestriction (embeddedAbsoluteRestrictionEquiv K E j)
    (stageOpenFixingSubgroup K E).toSubgroup.subtype A (separableMuTopRep K n)
    (separableMuTopRep E n) (embeddedMuTransport K E j n)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DiscreteTopology ↑A] in
theorem embeddedTateDualTransport_bijective :
    Function.Bijective (embeddedTateDualTransport K n A E j) := by
  let M := separableMuTopRep E n
  let N := separableMuTopRep K n
  let μ := embeddedMuTransport K E j n
  let : Module ℤ A := A.hV2
  let : Module ℤ M := M.hV2
  let : Module ℤ N := N.hV2
  let μ₀ : M →ₗ[ℤ] N := μ.hom.toContinuousLinearMap.toLinearMap
  let ζ := LinearEquiv.ofBijective μ₀ (embeddedMuTransport_bijective K E j n)
  constructor
  · intro a b hab
    change discreteLinearDualMap V M a = discreteLinearDualMap V M b
    apply LinearMap.ext
    intro x
    apply ζ.injective
    exact congrArg (fun l : D A => discreteLinearDualMap A N l x) hab
  · intro l
    let l₀ : DE := ζ.symm.toLinearMap.comp (discreteLinearDualMap A N l)
    refine ⟨l₀, ?_⟩
    change discreteLinearDualMap A N (embeddedTateDualTransport K n A E j l₀) =
      discreteLinearDualMap A N l
    exact LinearMap.ext fun x => ζ.apply_symm_apply (discreteLinearDualMap A N l x)

end Embedded

end ClassFieldTheory.Brauer
