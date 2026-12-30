/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.InvariantQuotient
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # A free twist at a fixed point in arbitrary characteristic -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory FiniteField

namespace AlgebraicGeometry.SemilinearDescent

variable {E L : Type u} [Field E] [Fintype E] [Field L] [Finite L] [Algebra E L]
    {Y : Scheme.{u}} [IsAffine Y]

local notation "F" => frobeniusAlgEquivOfAlgebraic E L

/-- A smooth dominant space over the original scheme with a free cyclic
action, an equivariant lift, and a rational point on the quotient. -/
structure FreeTwist (L : Type u) [Field L] [Finite L] [Algebra E L]
    (s : Y ⟶ Y) (x : Spec (.of E) ⟶ Y) where
  /-- Coordinate ring of the free locus. -/
  S : Type u
  /-- Ring structure. -/
  [ring : CommRing S]
  /-- The free locus is integral. -/
  [domain : IsDomain S]
  /-- Cyclic action. -/
  [action : MulSemiringAction Gal(L/E) S]
  /-- The action stays free after any base change. -/
  free : MulSemiringAction.HasUnitDifferences Gal(L/E) S
  /-- Projection, with extra affine coordinates. -/
  a : Spec (.of S) ⟶ Y
  /-- Lift of the prescribed point. -/
  b : Spec (.of L) ⟶ Spec (.of S)
  /-- Rational point of the invariant quotient. -/
  c : Spec (.of E) ⟶ Spec (.of (FixedPoints.subring S Gal(L/E)))
  /-- Smoothness of the projection. -/
  smooth : Smooth a
  /-- Dominance ensures density over the open. -/
  dominant : IsDominant a
  /-- Frobenius induces the given automorphism. -/
  act : specAction S (frobeniusAlgEquivOfAlgebraic E L) ≫ a = a ≫ s
  /-- Frobenius on the lifted point. -/
  frob : specAction L (frobeniusAlgEquivOfAlgebraic E L) ≫ b =
    b ≫ specAction S (frobeniusAlgEquivOfAlgebraic E L)
  /-- Compatibility with the original point. -/
  image : b ≫ a = Spec.algebraMap E L ≫ x
  /-- Compatibility with the quotient point. -/
  rational : b ≫ Spec.algebraMap (FixedPoints.subring S Gal(L/E)) S = Spec.algebraMap E L ≫ c

attribute [instance] FreeTwist.ring FreeTwist.domain FreeTwist.action

/-- This construction applies in particular when the fixed point has
positive characteristic and the generic point has characteristic zero. -/
theorem nonempty_freeTwist [IsIntegral Y] (s : Y ⟶ Y) [IsIso s] (x : Spec (.of E) ⟶ Y)
    (hx : x ≫ s = x) (hs : End.of s ^ Module.finrank E L = 1) :
    Nonempty (FreeTwist L s x) := by
  obtain ⟨d, hd⟩ := exists_section_action s hs
  let := MulSemiringAction.compHom Γ(Y, ⊤) d
  let y := Spec.preimage (x ≫ Y.isoSpec.hom)
  obtain ⟨S, _, _, _, i, b, hi, hj, hf, hb, he, ht⟩ :=
    MulSemiringAction.exists_free_frobenius_extension y.hom (section_action_fixed x hx d hd)
  obtain ⟨c, hc⟩ := MulSemiringAction.exists_invariant_point b ht
  let a := Spec.map (CommRingCat.ofHom i)
  have : Smooth a := HasRingHomProperty.Spec_iff.mpr hi
  have : IsDominant a := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot i).mp hj]; exact bot_le)⟩
  refine ⟨⟨S, hf, a ≫ Y.isoSpec.inv, Spec.map (CommRingCat.ofHom b),
    Spec.map (CommRingCat.ofHom c), inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩⟩
  · rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc, ← Category.assoc]
    unfold specAction a
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    refine RingHom.ext fun r ↦ ?_
    change F • i r = i (s.appTop.hom r)
    rw [← hd]
    exact (he F r).symm
  · unfold specAction
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (ht F r).symm)
  · have h : Spec.map (CommRingCat.ofHom b) ≫ a = Spec.algebraMap E L ≫
        (x ≫ Y.isoSpec.hom) := by
      unfold a Spec.algebraMap
      rw [← Spec.map_comp, ← Spec.map_preimage (x ≫ Y.isoSpec.hom), ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext hb
    rw [← Category.assoc, h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · unfold Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext hc.symm

end AlgebraicGeometry.SemilinearDescent
