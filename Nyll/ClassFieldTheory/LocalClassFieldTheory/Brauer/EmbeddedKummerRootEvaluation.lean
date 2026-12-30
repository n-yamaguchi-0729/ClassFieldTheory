/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.EmbeddedKummerCharacters

/-! # Evaluation of Kummer characters on the original roots -/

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
local notation "e" => embeddedAbsoluteRestrictionEquiv K E.toIntermediateField j

section KummerCharacters

variable (p : ℕ) [Fact p.Prime]

local notation "n" => (Subtype.mk p (Nat.Prime.pos (Fact.out : p.Prime)) : ℕ+)
local notation "Mu" => separableMuTopRep K p
local notation "ME" => separableMuTopRep E p
local notation "RS" => TopRep.res (Subgroup.subtype (OpenSubgroup.toSubgroup S)) Mu
local notation "PowerClasses" => Eˣ ⧸ MonoidHom.range (powMonoidHom p : Eˣ →* Eˣ)
local notation "stageCharacterEval" =>
  continuousCharacterEval (G := I) (H := I) RS

variable (ζ : E) (hζ : IsPrimitiveRoot ζ p) (hn : (p : E) ≠ 0)

/-- Evaluation at a subgroup element agrees with transport of the representing cocycle. -/
theorem embeddedKummerH1CharacterEquiv_π_apply (z : cocycles ME 1) (h : I) :
    stageCharacterEval h (embeddedKummerH1CharacterEquiv K E j p ζ hζ (π ME 1 z)) =
      embeddedMuTransport K E.toIntermediateField j p
        ((crossedHomOfCocycle ME z).toFun ((e).symm h)) :=
  (embeddedKummerH1CharacterEquivWithEvaluation K E j p ζ hζ).property z h

private theorem embeddedKummerCharacterEquiv_mk (a : Eˣ) :
    embeddedKummerCharacterEquiv K E j p ζ hζ hn (Additive.ofMul (QuotientGroup.mk a)) =
      embeddedKummerH1CharacterEquiv K E j p ζ hζ (separableKummerH1Class E n hn a) := by
  unfold embeddedKummerCharacterEquiv separableKummerH1Class
  rfl

/-- The characters are represented by the same original Kummer roots. -/
theorem embeddedKummerCharacterEquiv_mk_apply (a : Eˣ) (β : unitsRep E)
    (hβ : p • β = baseUnitValue E a) (h : I) :
    stageCharacterEval h (embeddedKummerCharacterEquiv K E j p ζ hζ hn
        (Additive.ofMul (QuotientGroup.mk a))) =
      embeddedMuTransport K E.toIntermediateField j p
        ((rootKummerCrossedHom E p a β hβ).toFun ((e).symm h)) := by
  rw [embeddedKummerCharacterEquiv_mk, separableKummerH1Class_eq_root E n hn a β hβ]
  refine (embeddedKummerH1CharacterEquiv_π_apply K E j p ζ hζ
    (rootKummerCrossedHom E p a β hβ).toCocycle h).trans ?_
  exact congrArg (embeddedMuTransport K E.toIntermediateField j p)
    (crossedHomOfCocycle_toCocycle ME (rootKummerCrossedHom E p a β hβ) ((e).symm h))

end KummerCharacters

end ClassFieldTheory.Brauer
