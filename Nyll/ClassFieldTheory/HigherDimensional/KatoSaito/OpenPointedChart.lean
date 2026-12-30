/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenAgreement
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ClosedPointRepresentatives

/-! # Integral affine neighbourhoods over an affine open -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {X Y : Scheme.{u}}

theorem over_base_left {W : X.Etale} (f : W ⟶ baseObject X) : f.left = W.hom :=
  (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)

/-- Pull an étale neighbourhood back to an open without changing the point's field. -/
theorem exists_refinement (j : Y ⟶ X) [IsOpenImmersion j] {L : Type u} [Field L]
    (x : Spec (.of L) ⟶ Y) {W : X.Etale} (r : W ⟶ baseObject X)
    (y : Spec (.of L) ⟶ W.left) (hy : y ≫ r.left = x ≫ j) :
    ∃ (V : Y.Etale) (_ : test j V ⟶ W) (z : Spec (.of L) ⟶ V.left),
      z ≫ V.hom = x := by
  rw [over_base_left] at hy
  let V := (smallEtaleBaseChange j).obj W
  let f : test j V ⟶ W := MorphismProperty.Over.homMk
    (pullback.fst W.hom j) (pullback.condition (f := W.hom) (g := j))
  exact ⟨V, f, pullback.lift y x hy, pullback.lift_snd _ _ _⟩

variable (R : Type u) [CommRing R] [IsDedekindDomain R]
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]

theorem exists_pointed_chart_over_open {L : Type u} [Field L]
    (χ : R →+* L) {W : X.Etale} (r : W ⟶ baseObject X)
    (y : Spec (.of L) ⟶ W.left) (hy : y ≫ r.left = Spec.map (CommRingCat.ofHom χ) ≫ j) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : test j (Affine.chart R S) ⟶ W) (σ : S →+* L), σ.comp (algebraMap R S) = χ := by
  obtain ⟨V, f, z, hz⟩ := exists_refinement j _ r y hy
  let t := (baseObject_isTerminal _).from V
  obtain ⟨S, _, _, _, _, g, σ, hσ⟩ :=
    Affine.exists_pointed_chart R χ t z (by rw [over_base_left, hz])
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, testMap j g ≫ f, σ, hσ⟩

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
