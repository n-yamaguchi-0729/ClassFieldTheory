/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.EmbeddedKummerRootEvaluation

/-! # Kummer characters and conjugation at an embedded Galois stage -/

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

private theorem embeddedMuTransport_stageConjugation (g : ΓK) (a : ME) :
    embeddedMuTransport K E.toIntermediateField j p
      (separableKummerConjugateRoots E (stageClosureAutomorphism K E j g) n a) =
      (Mu).ρ g (embeddedMuTransport K E.toIntermediateField j p a) := by
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Units.ext
  let a₀ : SeparableClosure E := (show Additive (SeparableClosure E)ˣ from a.val).toMul
  change j.symm (j (g (j.symm a₀))) = g (j.symm a₀)
  exact j.symm_apply_apply _

local notation "stageBaseAut" g:arg => AlgEquiv.toRingEquiv (finiteGaloisRestriction E g)
local notation "stageLift" g:arg => stageClosureAutomorphism K E j g
local notation "stageLiftCommutes" g:arg => stageClosureAutomorphism_algebraMap K E j g
local notation "stageConjugationPullback" g:arg =>
  separableKummerConjugationPullback E (stageBaseAut g) (stageLift g) (stageLiftCommutes g)
local notation "stageConjugationCoefficient" g:arg =>
  separableKummerConjugationCoefficient E (stageBaseAut g) (stageLift g) (stageLiftCommutes g) n

private theorem embeddedKummerConjugationPullback_apply (g : ΓK) (h : I) :
    (stageConjugationPullback g) ((e).symm (normalOpenConjugate S g h)) = (e).symm h := by
  let d := semilinearGaloisConjugateContinuousEquiv (stageBaseAut g) (stageLift g)
    (stageLiftCommutes g)
  have hd : d ((e).symm h) = (e).symm (normalOpenConjugate S g h) := by
    apply (e).eq_symm_apply.mpr
    exact (embeddedAbsoluteRestrictionEquiv_stageConjugation K E j g ((e).symm h)).trans
      (congrArg (normalOpenConjugate S g) ((e).apply_symm_apply h))
  exact d.symm_apply_eq.mpr hd.symm

private theorem map_eval_cocycle_one {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {X : TopRep.{u} ℤ G} {V : Type*}
    (r : G →ₜ* G) (φ : TopRep.res r.toMonoidHom X ⟶ X) (μ : X → V) (τ : V → V)
    (s t : G) (hs : r s = t) (hμ : ∀ a : X, μ (φ a) = τ (μ a))
    (a b : continuousCohomology 1 X → V)
    (ha : ∀ w, a (π X 1 w) = μ ((crossedHomOfCocycle X w).toFun s))
    (hb : ∀ w, b (π X 1 w) = μ ((crossedHomOfCocycle X w).toFun t))
    (z : continuousCohomology 1 X) : a (map r φ 1 z) = τ (b z) := by
  obtain ⟨w, rfl⟩ := π_surjective X 1 z
  have hπ : map r φ 1 (π X 1 w) = π X 1 (cocyclesMap r φ 1 w) :=
    ConcreteCategory.congr_hom (π_map r φ 1) w
  rw [hπ, ha, crossedHomOfCocycle_map_apply, hs, hμ, hb]

private theorem embeddedKummerH1CharacterEquiv_stageConjugation (g : ΓK)
    (z : continuousCohomology 1 ME) (h : I) :
    stageCharacterEval (normalOpenConjugate S g h)
      (embeddedKummerH1CharacterEquiv K E j p ζ hζ
        (map (stageConjugationPullback g) (stageConjugationCoefficient g) 1 z)) =
    (Mu).ρ g (stageCharacterEval h (embeddedKummerH1CharacterEquiv K E j p ζ hζ z)) := by
  let : LocallyCompactSpace Gal(SeparableClosure E/E) :=
    separableAbsoluteGalois_locallyCompact E.toIntermediateField
  let h₀ := normalOpenConjugate S g h
  let χ := embeddedKummerH1CharacterEquiv K E j p ζ hζ
  exact map_eval_cocycle_one (X := ME) (V := Mu)
    (stageConjugationPullback g) (stageConjugationCoefficient g)
    (embeddedMuTransport K E.toIntermediateField j p) ((Mu).ρ g)
    ((e).symm h₀) ((e).symm h) (embeddedKummerConjugationPullback_apply K E j g h)
    (embeddedMuTransport_stageConjugation K E j p g)
    (fun x => stageCharacterEval h₀ (χ x)) (fun x => stageCharacterEval h (χ x))
    (fun w => embeddedKummerH1CharacterEquiv_π_apply K E j p ζ hζ w h₀)
    (fun w => embeddedKummerH1CharacterEquiv_π_apply K E j p ζ hζ w h) z

/-- The Kummer character correspondence intertwines the actual Galois action
on power classes with conjugation on the subgroup and the original root action. -/
theorem embeddedKummerCharacterEquiv_conjugation (g : ΓK) (x : PowerClasses) (h : I) :
    stageCharacterEval (normalOpenConjugate S g h) (embeddedKummerCharacterEquiv K E j p ζ hζ hn
      (Additive.ofMul (separableKummerPowerClassConjugation E (stageBaseAut g) n x))) =
      (Mu).ρ g (stageCharacterEval h (embeddedKummerCharacterEquiv K E j p ζ hζ hn
        (Additive.ofMul x))) := by
  have hx := separableMuH1EquivPowerClasses_conjugation E
    (stageBaseAut g) (stageLift g) (stageLiftCommutes g) n hn x
  let eval (z : continuousCohomology 1 ME) := stageCharacterEval (normalOpenConjugate S g h)
    (embeddedKummerH1CharacterEquiv K E j p ζ hζ z)
  exact (congrArg eval hx.symm).trans (embeddedKummerH1CharacterEquiv_stageConjugation
    K E j p ζ hζ g (separableMuH1EquivPowerClasses E n hn x).toAdd h)

end KummerCharacters

end ClassFieldTheory.Brauer
