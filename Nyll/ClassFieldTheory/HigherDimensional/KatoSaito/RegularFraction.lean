/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.FibreValue
public import Nyll.SchemeTheory.Nisnevich.LocalSections

/-! # Clearing denominators near an étale point -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {Y : Scheme.{u}}

variable (p : Y ⟶ X) {V W : X.Etale}

variable [IsAffine X] [IsSchemeTheoreticallyDominant p] [QuasiCompact p]

theorem sub_mem_map_of_sub_mem (I : X.IdealSheafData) (f : W ⟶ V)
    (a b : Γ(V.left, ⊤))
    (h : a - b ∈ (I.ideal ⟨⊤, isAffineOpen_top X⟩).map V.hom.appTop.hom) :
    f.left.appTop a - f.left.appTop b ∈
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).map W.hom.appTop.hom := by
  let J := I.ideal ⟨⊤, isAffineOpen_top X⟩
  have h' := Ideal.mem_map_of_mem f.left.appTop.hom h
  have he : V.hom.appTop ≫ f.left.appTop = W.hom.appTop :=
    (Scheme.Hom.comp_appTop f.left V.hom).symm.trans
      (congrArg (fun g : W.left ⟶ X => g.appTop) (MorphismProperty.Over.w f))
  rw [map_sub, Ideal.map_map, ← CommRingCat.hom_comp, he] at h'
  exact h'

/-- If the numerator and denominator of a rational unit are both
invertible at a point and congruent modulo the pullback ideal, its
divisor vanishes in a neighbourhood of that point. -/
theorem principal_agreeAtPoint_zero_of_fraction (I : X.IdealSheafData) [IsAffine V.left]
    (s : (rationalUnits p).obj.obj (op V)) (a b : Γ(V.left, ⊤))
    (h : a - b ∈ (I.ideal ⟨⊤, isAffineOpen_top X⟩).map V.hom.appTop.hom)
    (he : fibreValue p V s * (pullback.fst V.hom p).appTop b =
      (pullback.fst V.hom p).appTop a)
    (x : V.left) (hx : x ∈ V.left.basicOpen (a * b)) :
    AgreeAtPoint (divisorSheaf p I) x ((principal p I).hom.app (op V) s) 0 := by
  let U := V.left.basicOpen (a * b)
  let W := Scheme.Etale.mk (U.ι ≫ V.hom)
  let f : W ⟶ V := MorphismProperty.Over.homMk U.ι rfl
  have : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsAffine W.left := inferInstanceAs (IsAffine U.toScheme)
  have hx' : x ∈ Set.range f.left := by
    change x ∈ Set.range U.ι
    rw [Scheme.Opens.range_ι]
    exact hx
  have hu : IsUnit (f.left.appTop.hom (a * b)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(U, ⊤)) (a * b)
  rw [map_mul] at hu
  obtain ⟨ha, hb⟩ := (Commute.all _ _).isUnit_mul_iff.mp hu
  apply agreeAtPoint_of_map_eq f hx'
  rw [map_zero, ← NatTrans.naturality_apply (principal p I).hom]
  exact principal_eq_zero_of_unit_fraction p I _ _ _ ha hb
    (sub_mem_map_of_sub_mem I f a b h) (fibreValue_fraction_map p f s a b he)

end HigherDimensionalClassFieldTheory.KatoSaito
