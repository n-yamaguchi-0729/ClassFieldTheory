/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverDegree
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PointedDeckPrimaryConjugation
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.ProCGroups.Abelian.TransferKernel

/-! # Transfer and deck translates on abelianized fundamental groups -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open EtaleFundamentalGroups ProCGroups.FiniteStepSolvableQuotients

namespace AlgebraicGeometry.FiniteEtale

/-- A connected base change of a Galois cover is Galois. Here the
projection to the new base is the first projection of the pullback. -/
theorem isGalois_mk_pullback_fst {S X Y : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace X]
    (p : X ⟶ S) (f : Y ⟶ S) [IsFiniteEtale f] (h : IsGalois (mk f))
    [ConnectedSpace ↥(Limits.pullback p f : Scheme.{u})]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Limits.pullback p f) :
    IsGalois (mk (Limits.pullback.fst p f)) := by
  let W := mk (Limits.pullback.fst p f)
  have : ConnectedSpace W.left := ‹ConnectedSpace ↥(Limits.pullback p f : Scheme.{u})›
  have : IsConnected W := isConnected_of_connectedSpace_left W
  let e : W ≅ (pullback p).obj (mk f) :=
    MorphismProperty.Over.isoMk (Limits.pullbackSymmetry p f)
      (Limits.pullbackSymmetry_hom_comp_snd _ _)
  exact isGalois_of_mono_pullback p (y ≫ W.hom) (mk f) W e.hom (liftedFiberPoint W y)

variable {X : Scheme.{u}} [ConnectedSpace X] (W : FiniteEtale X) [ConnectedSpace W.left]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (y : Spec (.of Ω) ⟶ W.left) (x : Spec (.of Ω') ⟶ X)

local notation "G" => π₁ᵉᵗ(y ≫ W.hom)
local notation "πi" => fundamentalGroupHom W.hom y
local notation "Ab" => TopologicalAbelianization.mk

omit [ConnectedSpace X] in
/-- On abelianization an arbitrary fibre-functor comparison gives the same
endomorphism as the canonical base-point-independent homomorphism. -/
theorem abelianFundamentalGroupHom_deck
    (d : W.left ⟶ W.left) (t : pullback d ⋙ fiber y ≅ fiber y) (a : π₁ᵉᵗ(y)) :
    abelianFundamentalGroupHom y d y (Ab _ a) = Ab _ (autHomOfCompIso (pullback d) t a) := by
  let e := pullbackFiberIso d y
  rw [abelianFundamentalGroupHom_mk y d y (e.symm ≪≫ t), fundamentalGroupHom,
    autHomOfCompIso_apply, autHomOfCompIso_apply, ← Iso.trans_conjAut]
  have he : e ≪≫ (e.symm ≪≫ t) = t := by
    apply Iso.ext
    exact e.hom_inv_id_assoc t.hom
  rw [he]

local instance : ConnectedSpace ((Functor.fromPUnit X).obj W.right : Scheme) :=
  inferInstanceAs (ConnectedSpace X)

/-- For a connected finite étale Galois cover, any class sent to one
downstairs has a product of deck translates equal to one upstairs. There
is one translate for each sheet, counted with multiplicity. -/
theorem exists_deck_prod_eq_one (hW : IsGalois W)
    (a : TopologicalAbelianization π₁ᵉᵗ(y))
    (ha : abelianFundamentalGroupHom y W.hom x a = 1) :
    ∃ σ : Fin (W.hom.finrank ((y ≫ W.hom) (IsLocalRing.closedPoint Ω))) → Aut W,
      ∏ j, abelianFundamentalGroupHom y (σ j).asIso.hom.left y a = 1 := by
  obtain ⟨a, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
  have hk : Ab G (πi a) = 1 := by
    apply (abelianBasePoint (y ≫ W.hom) x).injective
    rw [map_one]
    exact ha
  have hN : (πi).toMonoidHom.range.Normal := by
    have he : (πi).toMonoidHom.range = MulAction.stabilizer G (liftedFiberPoint W y) :=
      pointedFundamentalGroupHom_range_eq_stabilizer W y _ rfl
    rw [he]
    exact stabilizer_normal_of_isGalois (fiber (y ≫ W.hom)) W (liftedFiberPoint W y)
  obtain ⟨hi, he⟩ := fundamentalGroupHom_injective_and_index_eq_finrank W y
  have hf : (πi).toMonoidHom.range.FiniteIndex :=
    ⟨he.symm ▸ (Nat.ne_of_gt (Scheme.Hom.one_le_finrank_map W.hom
      (y (IsLocalRing.closedPoint Ω))))⟩
  obtain ⟨b, hb, hp⟩ := exists_conjugates_prod_eq_one πi hi hN hf a hk
  rw [← he]
  have hs (j : Fin (πi).toMonoidHom.range.index) :
      ∃ σ : Aut W, abelianFundamentalGroupHom y σ.asIso.hom.left y (Ab _ a) = Ab _ (b j) := by
    obtain ⟨g, hg⟩ := hb j
    let q := finiteEtaleGaloisCoverQuotientMonoidHom (y ≫ W.hom) W hW (liftedFiberPoint W y)
    let σ := (q g).unop
    obtain ⟨t, ht⟩ := EtaleFundamentalGroups.exists_inverseDeckPointedAction W hW y g
    refine ⟨σ⁻¹, ?_⟩
    exact (abelianFundamentalGroupHom_deck W y _ t a).trans
      (congrArg (Ab _) (hi ((ht a).trans hg.symm)))
  choose σ hσ using hs
  exact ⟨σ, (Finset.prod_congr rfl fun j _ ↦ hσ j).trans hp⟩

end AlgebraicGeometry.FiniteEtale
