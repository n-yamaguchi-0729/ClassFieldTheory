/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.EmbeddedCorestriction
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.EmbeddedKummerTrace
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.KummerConjugation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTateDualExactness
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePairing
public import Nyll.GaloisCohomology.Topology.ContinuousCharacterDuality
public import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv
public import Mathlib.Tactic.Group

/-! # Kummer classes as characters of the embedded fixing subgroup -/

@[expose] public section

open CategoryTheory ContinuousCohomology KummerTheory TopRep

noncomputable section

namespace ClassFieldTheory.Brauer

universe u

attribute [local instance] stageSeparableClosureAlgebra

/-- The map of a continuous group equivalence and a coefficient isomorphism,
as an additive equivalence on the same cohomology groups. -/
def groupEquivCohomologyAddEquiv {Γ₀ Γ₁ : Type u} [Group Γ₀] [Group Γ₁]
    [TopologicalSpace Γ₀] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₀] [IsTopologicalGroup Γ₁]
    (r : Γ₁ ≃ₜ* Γ₀) {A : TopRep.{u} ℤ Γ₀} {B : TopRep.{u} ℤ Γ₁}
    (a : TopRep.res r.toMonoidHom A ≅ B) (d : ℕ) :
    continuousCohomology d A ≃+ continuousCohomology d B :=
  AddEquiv.ofBijective (map (ContinuousMonoidHom.ofClass r) a.hom d).hom.toLinearMap.toAddMonoidHom
    (map_bijective_of_groupEquiv r a d)

private theorem groupEquivCohomologyAddEquiv_π {Γ₀ Γ₁ : Type u} [Group Γ₀] [Group Γ₁]
    [TopologicalSpace Γ₀] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₀] [IsTopologicalGroup Γ₁]
    (r : Γ₁ ≃ₜ* Γ₀) {M : TopRep.{u} ℤ Γ₀} {N : TopRep.{u} ℤ Γ₁}
    (a : TopRep.res r.toMonoidHom M ≅ N) (d : ℕ) (z : cocycles M d) :
    groupEquivCohomologyAddEquiv r a d (π M d z) =
      π N d (cocyclesMap (ContinuousMonoidHom.ofClass r) a.hom d z) :=
  ConcreteCategory.congr_hom (π_map (ContinuousMonoidHom.ofClass r) a.hom d) z

/-- The character description after transport along an actual group and coefficient equivalence. -/
def transportedTrivialH1CharacterEquiv {G J : Type u} [Group G] [Group J]
    [TopologicalSpace G] [TopologicalSpace J] [IsTopologicalGroup G] [IsTopologicalGroup J]
    [CompactSpace J] {X : TopRep.{u} ℤ G} {Y : TopRep.{u} ℤ J}
    (r : J ≃ₜ* G) (μ : TopRep.res r.toMonoidHom X ≅ Y) (p : ℕ) [Fact p.Prime]
    (hY : ∀ g : J, ∀ a : Y, Y.ρ g a = a) (hpY : ∀ a : Y, p • a = 0) :
    continuousCohomology 1 X ≃+ Additive (J →ₜ* Multiplicative Y) :=
  (groupEquivCohomologyAddEquiv r μ 1).trans (trivialH1ContinuousCharacterEquiv Y hY p hpY)

/-- The crossed homomorphism of a mapped cocycle uses the original group and coefficient maps. -/
theorem crossedHomOfCocycle_map_apply {G J : Type u} [Group G] [Group J]
    [TopologicalSpace G] [TopologicalSpace J] [IsTopologicalGroup G] [IsTopologicalGroup J]
    [LocallyCompactSpace G] [LocallyCompactSpace J] {X : TopRep.{u} ℤ G} {Y : TopRep.{u} ℤ J}
    (r : J →ₜ* G) (φ : TopRep.res r.toMonoidHom X ⟶ Y) (z : cocycles X 1) (h : J) :
    (crossedHomOfCocycle Y (cocyclesMap r φ 1 z)).toFun h =
      φ ((crossedHomOfCocycle X z).toFun (r h)) := by
  change ((homogeneousCochains Y).iCycles 1 (cocyclesMap r φ 1 z)).val 1 h =
    φ (((homogeneousCochains X).iCycles 1 z).val 1 (r h))
  let ev (g : G) := φ (((homogeneousCochains X).iCycles 1 z).val g (r h))
  have hpoint :
      ((homogeneousCochains Y).iCycles 1 (cocyclesMap r φ 1 z)).val 1 h = ev (r 1) := by
    change resolutionTupleHomeomorph J Y 2
      ((homogeneousCochains Y).iCycles 1 (cocyclesMap r φ 1 z)).val ![1, h] = _
    rw [cochainOfMappedCocycle, resolutionTupleHomeomorph_cochainsMap]
    rfl
  exact hpoint.trans (congrArg ev r.map_one)

/-- The transported character evaluates an actual degree-one cocycle at the same element. -/
theorem transportedTrivialH1Character_π_apply {G J : Type u} [Group G] [Group J]
    [TopologicalSpace G] [TopologicalSpace J] [IsTopologicalGroup G] [IsTopologicalGroup J]
    [LocallyCompactSpace G] [CompactSpace J] {X : TopRep.{u} ℤ G} {Y : TopRep.{u} ℤ J}
    (r : J ≃ₜ* G) (μ : TopRep.res r.toMonoidHom X ≅ Y) (p : ℕ) [Fact p.Prime]
    (hY : ∀ g : J, ∀ a : Y, Y.ρ g a = a) (hpY : ∀ a : Y, p • a = 0)
    (z : cocycles X 1) (h : J) :
    ((transportedTrivialH1CharacterEquiv r μ p hY hpY (π X 1 z)).toMul h).toAdd =
      μ.hom ((crossedHomOfCocycle X z).toFun (r h)) := by
  let r₀ : J →ₜ* G := ContinuousMonoidHom.ofClass r
  let φ : TopRep.res r₀.toMonoidHom X ⟶ Y := μ.hom
  let χ := trivialH1ContinuousCharacterEquiv Y hY p hpY
  calc
    _ = ((χ (π Y 1 (cocyclesMap r₀ φ 1 z))).toMul h).toAdd :=
      congrArg (fun y => ((χ y).toMul h).toAdd) (groupEquivCohomologyAddEquiv_π r μ 1 z)
    _ = (crossedHomOfCocycle Y (cocyclesMap r₀ φ 1 z)).toFun h :=
      trivialH1ContinuousCharacterEquiv_π_apply Y hY p hpY (cocyclesMap r₀ φ 1 z) h
    _ = _ := crossedHomOfCocycle_map_apply r₀ φ z h

variable (K : Type u) [Field K]
    (E : FiniteGaloisIntermediateField K (SeparableClosure K))
    (j : SeparableClosure K ≃ₐ[E] SeparableClosure E)

local notation "Ω" => SeparableClosure K
local notation "ΓK" => Gal(Ω/K)
local notation "S" => stageOpenFixingSubgroup K E.toIntermediateField
local notation "I" => Subtype (fun g : ΓK => g ∈ OpenSubgroup.toSubgroup S)
local notation "e" => embeddedAbsoluteRestrictionEquiv K E.toIntermediateField j

local instance stageOpenFixingSubgroup_normal : (S : Subgroup ΓK).Normal :=
  IsGalois.fixingSubgroup_normal_of_isGalois E.toIntermediateField

/-- The ambient automorphism conjugated by the actual comparison of closures. -/
def stageClosureAutomorphism (g : ΓK) : SeparableClosure E ≃+* SeparableClosure E :=
  j.symm.toRingEquiv.trans (g.toRingEquiv.trans j.toRingEquiv)

theorem stageClosureAutomorphism_algebraMap (g : ΓK) (x : E) :
    stageClosureAutomorphism K E j g (algebraMap E (SeparableClosure E) x) =
      algebraMap E (SeparableClosure E) (finiteGaloisRestriction E g x) := by
  change j (g (j.symm (algebraMap E (SeparableClosure E) x))) = _
  exact (congrArg (fun y => j (g y)) (j.symm.commutes x)).trans
    ((congrArg j (finiteGaloisRestriction_commutes E g x).symm).trans
      (j.commutes (finiteGaloisRestriction E g x)))

/-- The Galois map to the actual open subgroup identifies semilinear
conjugation with conjugation in the original absolute group. -/
theorem embeddedAbsoluteRestrictionEquiv_stageConjugation (g : ΓK)
    (σ : Gal(SeparableClosure E/E)) :
    e (semilinearGaloisConjugateContinuousEquiv (finiteGaloisRestriction E g).toRingEquiv
        (stageClosureAutomorphism K E j g) (stageClosureAutomorphism_algebraMap K E j g) σ) =
      normalOpenConjugate S g (e σ) := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  change j.symm (semilinearGaloisConjugateContinuousEquiv (finiteGaloisRestriction E g).toRingEquiv
    (stageClosureAutomorphism K E j g) (stageClosureAutomorphism_algebraMap K E j g) σ (j x)) =
      g (j.symm (σ (j (g.symm x))))
  rw [semilinearGaloisConjugateContinuousEquiv_apply, semilinearGaloisConjugate_apply]
  change j.symm (j (g (j.symm (σ (j (g.symm (j.symm (j x)))))))) = _
  rw [j.symm_apply_apply, j.symm_apply_apply]

/-- At a Galois stage of degree prime to the coefficient prime, the original
absolute degree-one group is the actual subgroup of invariant characters. -/
def coprimeStageH1CharacterEquiv (A : TopRep.{u} ℤ ΓK) [DiscreteTopology A]
    (p : ℕ) [Fact p.Prime] (hpA : ∀ a : A, p • a = 0)
    (hdeg : ¬ p ∣ Module.finrank K E) (hfix : ∀ (g : I) (a : A), A.ρ (g : ΓK) a = a) :
    continuousCohomology 1 A ≃+ normalOpenInvariantCharacters A S :=
  normalOpenH1RestrictionEquiv A S hfix p hpA (by
    change ¬ p ∣ E.toIntermediateField.fixingSubgroup.index
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index Ω E.toIntermediateField]
    exact hdeg)

section KummerCharacters

variable (p : ℕ) [Fact p.Prime]

local notation "n" => (Subtype.mk p (Nat.Prime.pos (Fact.out : p.Prime)) : ℕ+)
local notation "Mu" => separableMuTopRep K p
local notation "ME" => separableMuTopRep E p
local notation "RS" => TopRep.res (Subgroup.subtype (OpenSubgroup.toSubgroup S)) Mu
local notation "PowerClasses" => Eˣ ⧸ MonoidHom.range (powMonoidHom p : Eˣ →* Eˣ)
local notation "StageCharacters" => Additive (I →ₜ* Multiplicative RS)

/-- A primitive root in the finite stage makes the original fixing subgroup
act trivially on the entire separable roots-of-unity coefficient. -/
theorem stageOpenFixingSubgroup_mu_fixed (ζ : E) (hζ : IsPrimitiveRoot ζ p) (h : I) (a : Mu) :
    (Mu).ρ (h : ΓK) a = a := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hζ' : IsPrimitiveRoot (ζ : Ω) p :=
    hζ.map_of_injective (f := E.toIntermediateField.val) E.toIntermediateField.val.injective
  let a₀ : Ωˣ := (show Additive Ωˣ from a.val).toMul
  have hp : (a₀ : Ω) ^ p = 1 :=
    congrArg (fun (t : Additive Ωˣ) => (t.toMul : Ω)) a.property
  obtain ⟨i, _, hi⟩ := hζ'.eq_pow_of_pow_eq_one hp
  have hfix : (h : ΓK) (ζ : Ω) = (ζ : Ω) :=
    (IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField (h : ΓK)).mp h.property
      (ζ : Ω) ζ.property
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Units.ext
  change (h : ΓK) (a₀ : Ω) = (a₀ : Ω)
  rw [← hi, map_pow, hfix]

variable (ζ : E) (hζ : IsPrimitiveRoot ζ p) (hn : (p : E) ≠ 0)

/-- The original Kummer coefficient map as an isomorphism over the open subgroup. -/
def embeddedMuCoefficientIso :
    TopRep.res ((e).symm.toMonoidHom) ME ≅ RS :=
  let _ : DiscreteTopology RS := separableMuTopRep_discrete K p
  discreteCoefficientIsoOfBijective (embeddedMuTransport K E.toIntermediateField j p)
    (embeddedMuTransport_bijective K E.toIntermediateField j p)

/-- The H¹ comparison retains the original Kummer cocycle under character evaluation. -/
def embeddedKummerH1CharacterEquivWithEvaluation :
    {q : continuousCohomology 1 ME ≃+ StageCharacters //
      ∀ (z : cocycles ME 1) (h : I), ((q (π ME 1 z)).toMul h).toAdd =
        embeddedMuTransport K E.toIntermediateField j p
          ((crossedHomOfCocycle ME z).toFun ((e).symm h))} := by
  let : LocallyCompactSpace Gal(SeparableClosure E/E) :=
    separableAbsoluteGalois_locallyCompact E.toIntermediateField
  let : CompactSpace I := isCompact_iff_compactSpace.mp (S).isClosed.isCompact
  let r : I ≃ₜ* Gal(SeparableClosure E/E) := (e).symm
  let i : TopRep.res r.toMonoidHom ME ≅ RS := embeddedMuCoefficientIso K E j p
  let hfix := stageOpenFixingSubgroup_mu_fixed K E p ζ hζ
  let hmu := separableMuTopRep_nsmul_eq_zero K p
  refine ⟨transportedTrivialH1CharacterEquiv r i p hfix hmu, ?_⟩
  intro z h
  exact transportedTrivialH1Character_π_apply (X := ME) (Y := RS) r i p hfix hmu z h

/-- The embedded degree-one group as characters of the original fixing subgroup. -/
def embeddedKummerH1CharacterEquiv :
    continuousCohomology 1 ME ≃+ StageCharacters :=
  (embeddedKummerH1CharacterEquivWithEvaluation K E j p ζ hζ).val

/-- Actual Kummer power classes give the continuous characters of the open
fixing subgroup with values in the original base roots of unity. -/
def embeddedKummerCharacterEquiv : Additive PowerClasses ≃+ StageCharacters :=
  let Q := Additive PowerClasses
  let X := continuousCohomology 1 ME
  let k : Q ≃+ X := (separableMuH1EquivPowerClasses E n hn).toAdditive
  k.trans (embeddedKummerH1CharacterEquiv K E j p ζ hζ)

end KummerCharacters

end ClassFieldTheory.Brauer
