/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.InvariantQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup

/-! # Geometric fibres and deck group of the invariant spectrum -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry.SemilinearDescent

namespace AlgebraicGeometry.FiniteEtale

variable {G : Type*} [Group G] [Finite G] {S : Type u} [CommRing S] [IsDomain S]
    [Algebra.FiniteType ℤ S] [MulSemiringAction G S] (h : MulSemiringAction.HasUnitDifferences G S)

local notation "A" => FixedPoints.subring S G
local notation "q" => Spec.algebraMap A S

omit [IsDomain S] in
/-- The finite étale cover supplied by the invariant ring. -/
def invariantCover (h : MulSemiringAction.HasUnitDifferences G S) : FiniteEtale (Spec (.of A)) :=
  have : IsFiniteEtale q := IsFiniteEtale.of_stacks (quotient_finite_etale h)
  FiniteEtale.mk q

omit [IsDomain S] in
/-- The deck action is opposite to the action on functions. -/
def invariantDeck (h : MulSemiringAction.HasUnitDifferences G S) :
    G →* (Aut (invariantCover h))ᵐᵒᵖ where
  toFun g := MulOpposite.op (Aut.of <| MorphismProperty.Over.isoMk
    (show Spec (.of S) ≅ Spec (.of S) from
      ⟨specAction S g, specAction S g⁻¹,
        by rw [← specAction_mul, mul_inv_cancel, specAction_one],
        by rw [← specAction_mul, inv_mul_cancel, specAction_one]⟩)
    (specAction_quotient g))
  map_one' := by
    apply MulOpposite.unop_injective
    apply Aut.ext
    apply Iso.ext
    apply MorphismProperty.Comma.Hom.ext'
    apply Over.OverMorphism.ext
    exact specAction_one S (G := G)
  map_mul' g k := by
    apply MulOpposite.unop_injective
    apply Aut.ext
    apply Iso.ext
    apply MorphismProperty.Comma.Hom.ext'
    apply Over.OverMorphism.ext
    exact specAction_mul S g k

omit [IsDomain S] [Algebra.FiniteType ℤ S] in
include h in
theorem invariantCover_translate {K : Type u} [Field K]
    (x y : Spec (.of K) ⟶ Spec (.of S)) (he : x ≫ q = y ≫ q) :
    ∃ g : G, x ≫ specAction S g = y := by
  have hr : CommRingCat.ofHom (algebraMap A S) ≫ Spec.preimage y =
      CommRingCat.ofHom (algebraMap A S) ≫ Spec.preimage x := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact he.symm
  obtain ⟨g, hg⟩ := h.exists_translate (Spec.preimage y).hom (Spec.preimage x).hom
    (fun b ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) b)
  refine ⟨g, ?_⟩
  unfold specAction
  rw [← Spec.map_preimage x, ← Spec.map_comp, ← Spec.map_preimage y]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (hg a).symm))

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of (FixedPoints.subring S G)))

omit [IsDomain S] in
theorem invariantDeck_transitive (x y : (fiber z).obj (invariantCover h)) :
    ∃ g : G, (invariantDeck h g).unop • x = y := by
  let a := fiberObjEquivHom z (invariantCover h)
  obtain ⟨g, hg⟩ := invariantCover_translate h (a x).left (a y).left
    ((Over.w (a x)).trans (Over.w (a y)).symm)
  refine ⟨g, a.injective ?_⟩
  change fiberObjEquivHom z (invariantCover h)
    ((fiber z).map (invariantDeck h g).unop.asIso.hom x) = a y
  rw [← fiberObjEquivHom_naturality]
  exact Over.OverMorphism.ext hg

include z in
theorem invariantCover_galois : IsGalois (invariantCover h) := by
  have : ConnectedSpace (invariantCover h).left :=
    inferInstanceAs (ConnectedSpace (Spec (.of S)))
  have := isConnected_of_connectedSpace_left (invariantCover h)
  refine (isGalois_iff_pretransitive (fiber z) _).mpr ⟨fun x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := invariantDeck_transitive h z x y
  exact ⟨_, hg⟩

include z in
theorem invariantDeck_bijective : Function.Bijective (invariantDeck h) := by
  have := invariantCover_galois h z
  constructor
  · apply (injective_iff_map_eq_one (invariantDeck h)).mpr
    intro g hg
    have he : specAction S g = 𝟙 _ :=
      congrArg (fun d : (Aut (invariantCover h))ᵐᵒᵖ ↦ d.unop.asIso.hom.left) hg
    unfold specAction at he
    rw [← Spec.map_id] at he
    have hh := congrArg CommRingCat.Hom.hom (Spec.map_injective he)
    by_contra hn
    obtain ⟨r, hr⟩ := h g hn
    have hr' : g • r = r := DFunLike.congr_fun hh r
    rw [hr', sub_self] at hr
    exact hr.ne_zero rfl
  · intro d
    let x : (fiber z).obj (invariantCover h) := Classical.arbitrary _
    obtain ⟨g, hg⟩ := invariantDeck_transitive h z x (d.unop • x)
    exact ⟨g, MulOpposite.unop_injective
      ((evaluationEquivOfIsGalois (fiber z) _ x).injective hg)⟩

end AlgebraicGeometry.FiniteEtale
