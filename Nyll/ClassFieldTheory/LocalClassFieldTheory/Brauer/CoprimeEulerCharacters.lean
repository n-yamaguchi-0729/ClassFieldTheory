/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.EmbeddedKummerConjugation

/-! # The degree-one characters at an actual coprime Galois stage -/

@[expose] public section

open CategoryTheory ContinuousCohomology KummerTheory TopRep

noncomputable section

namespace ClassFieldTheory.Brauer

universe u

attribute [local instance] stageSeparableClosureAlgebra stageOpenFixingSubgroup_normal

variable (K : Type u) [Field K]
    (E : FiniteGaloisIntermediateField K (SeparableClosure K))
    (j : SeparableClosure K ≃ₐ[E] SeparableClosure E)

local notation "Ω" => SeparableClosure K
local notation "ΓK" => Gal(Ω/K)
local notation "S" => stageOpenFixingSubgroup K E.toIntermediateField
local notation "I" => Subtype (fun g : ΓK => g ∈ OpenSubgroup.toSubgroup S)

section KummerCharacters

variable (p : ℕ) [Fact p.Prime]

local notation "n" => (Subtype.mk p (Nat.Prime.pos (Fact.out : p.Prime)) : ℕ+)
local notation "Mu" => separableMuTopRep K p
local notation "RS" => TopRep.res (Subgroup.subtype (OpenSubgroup.toSubgroup S)) Mu
local notation "PowerClasses" => Eˣ ⧸ MonoidHom.range (powMonoidHom p : Eˣ →* Eˣ)
local notation "stageCharacterEval" =>
  continuousCharacterEval (G := I) (H := I) RS

variable (ζ : E) (hζ : IsPrimitiveRoot ζ p) (hn : (p : E) ≠ 0)

local notation "stageBaseAut" g:arg => AlgEquiv.toRingEquiv (finiteGaloisRestriction E g)

variable (A : TopRep.{u} ℤ Gal(SeparableClosure K/K)) [Finite A] [DiscreteTopology A]

local notation "D" => discreteLinearDual (R := ℤ) (G := ΓK) A (Mu)
local notation "Chars" => Additive (I →ₜ* Multiplicative (Mu))

local instance powerClassesIntegralModule : Module ℤ (Additive PowerClasses) :=
  @AddCommGroup.toIntModule (Additive PowerClasses)
    (@Additive.addCommGroup PowerClasses (QuotientGroup.Quotient.commGroup _))

local instance stageCharacterIntegralModule : Module ℤ Chars :=
  AddCommGroup.toIntModule _

/-- The actual linear maps from the twisted dual into finite-stage power
classes, equivariant for the prescribed actions. -/
def coprimeKummerPowerClassMaps : Set (D →ₗ[ℤ] Additive PowerClasses) :=
  {f | ∀ (g : ΓK) (l : D), f ((D).ρ g l) = Additive.ofMul
    (separableKummerPowerClassConjugation E (finiteGaloisRestriction E g).toRingEquiv n
      (f l).toMul)}

/-- Conjugating an open subgroup element back by the original element is the identity. -/
theorem normalOpenConjugate_inverse (g : ΓK) (h : I) :
    normalOpenConjugate S g (normalOpenConjugate S g⁻¹ h) = h := by
  apply Subtype.ext
  change g * (g⁻¹ * (h : ΓK) * (g⁻¹)⁻¹) * g⁻¹ = (h : ΓK)
  group

/-- Actual coprime Galois-stage degree one is the Hom into power classes
from the original Tate dual. -/
def coprimeStageH1KummerPowerClassEquiv (hnK : (p : K) ≠ 0)
    (hA : ∀ a : A, p • a = 0) (hdeg : ¬p ∣ Module.finrank K E)
    (hfix : ∀ (h : I) (a : A), A.ρ (h : ΓK) a = a) :
    continuousCohomology 1 A ≃ coprimeKummerPowerClassMaps K E p A := by
  let : Finite Mu := separableMuTopRep_finite K n hnK
  let hbid := separableMu_bidual_bijective K n hnK A hA
  let Φadd : Additive PowerClasses ≃+ Chars := embeddedKummerCharacterEquiv K E j p ζ hζ hn
  let Φ : Additive PowerClasses ≃ₗ[ℤ] Chars :=
    @AddEquiv.toIntLinearEquiv (Additive PowerClasses) Chars
      (@Additive.addCommGroup PowerClasses (QuotientGroup.Quotient.commGroup _))
      (inferInstance : AddCommGroup Chars) inferInstance inferInstance Φadd
  let t : (D →ₗ[ℤ] Chars) ≃ (D →ₗ[ℤ] Additive PowerClasses) :=
    (LinearEquiv.congrRight Φ.symm).toEquiv
  have hS : ¬p ∣ (S).toSubgroup.index := by
    change ¬p ∣ E.toIntermediateField.fixingSubgroup.index
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index Ω E.toIntermediateField]
    exact hdeg
  refine (normalOpenH1DualCharacterEquiv A Mu hbid S p hA hS hfix).trans
    (t.subtypeEquiv fun f => ?_)
  change f ∈ normalOpenDualCharacterMaps A Mu S ↔ t f ∈ coprimeKummerPowerClassMaps K E p A
  have hΦ (l : D) : Φ ((t f) l) = f l := Φ.apply_symm_apply (f l)
  let κ (g : ΓK) (x : Additive PowerClasses) : Additive PowerClasses :=
    Additive.ofMul (separableKummerPowerClassConjugation E (stageBaseAut g) n x.toMul)
  let eval (h : I) (χ : Chars) : Mu := stageCharacterEval h χ
  have hκ (g : ΓK) (l : D) (h : I) :
      eval (normalOpenConjugate S g h) (Φ (κ g ((t f) l))) =
        (Mu).ρ g (eval h (f l)) :=
    (embeddedKummerCharacterEquiv_conjugation K E j p ζ hζ hn g ((t f) l).toMul h).trans
      (congrArg ((Mu).ρ g) (congrArg (eval h) (hΦ l)))
  constructor
  · intro hf g l
    change (t f) ((D).ρ g l) = κ g ((t f) l)
    apply Φ.injective
    apply Additive.toMul.injective
    apply ContinuousMonoidHom.ext
    intro h
    have surj : Function.Surjective (normalOpenConjugate S g) :=
      fun x => ⟨normalOpenConjugate S g⁻¹ x, normalOpenConjugate_inverse K E g x⟩
    obtain ⟨h, rfl⟩ := surj h
    apply Multiplicative.toAdd.injective
    exact (congrArg (eval (normalOpenConjugate S g h)) (hΦ ((D).ρ g l))).trans
      ((hf g l h).trans (hκ g l h).symm)
  · intro hf g l h
    have hκf : (t f) ((D).ρ g l) = κ g ((t f) l) := hf g l
    let h₀ := normalOpenConjugate S g h
    change eval h₀ (f ((D).ρ g l)) = (Mu).ρ g (eval h (f l))
    exact (congrArg (eval h₀) ((hΦ _).symm.trans (congrArg Φ hκf))).trans (hκ g l h)

end KummerCharacters

end ClassFieldTheory.Brauer
