/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataOpen
public import Nyll.EtaleFundamentalGroups.CoveringData.Realizability
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CharacterGluing
import Nyll.SchemeTheory.LocalGeometry.Normality
import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyPullbackIso

/-! # Gluing nonabelian realizations over two opens -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open ProCGroups.ProC.OpenNormalSubgroup

namespace IsCoveringDatum

variable [IsIntegral X] (h : IsCoveringDatum p D) (hX : IsRegular X)

local notation "i₁" U:max V:max => X.homOfLE (inf_le_left : U ⊓ V ≤ U)
local notation "i₂" U:max V:max => X.homOfLE (inf_le_right : U ⊓ V ≤ V)

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

include h hX in
/-- Density identifies the kernels on the overlap. After descent through
one open immersion the two homomorphisms have the same target and agree
literally on the overlap, so they glue. -/
theorem realizable_of_sup_eq_top (U V : X.Opens)
    [IsIntegral U.toScheme] [IsIntegral V.toScheme] (hs : U ⊔ V = ⊤)
    (hU : (D.pull U.ι).Realizable) (hV : (D.pull V.ι).Realizable) :
    D.Realizable := by
  have := p.arithmetic_noetherian
  have := isNormal_of_isRegular X hX
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  have hp : (pullback (U ⊔ V).ι).EssSurj := by
    rw [hs]
    let E : FiniteEtale X ≌ FiniteEtale (⊤ : X.Opens).toScheme :=
      MorphismProperty.Over.pullbackIso (@IsFiniteEtale : MorphismProperty Scheme.{u}) ⊤
        X.topIso.symm
    have : (pullback (⊤ : X.Opens).ι).IsEquivalence := E.isEquivalence_functor
    infer_instance
  have hu : (U : Set X).Nonempty := ⟨_, (Classical.arbitrary U.toScheme).property⟩
  have hv : (V : Set X).Nonempty := ⟨_, (Classical.arbitrary V.toScheme).property⟩
  obtain ⟨a, ha⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hu hv
  let R := (U ⊓ V : X.Opens)
  have : Nonempty R.toScheme := ⟨⟨a, ha⟩⟩
  have : IsIntegral R.toScheme := isIntegral_of_isOpenImmersion R.ι
  have := isNormal_of_isRegular _ (hX.restrict R)
  let z := R.toScheme.algClosedPointHom ⟨a, ha⟩
  let u := z ≫ i₁ U V
  let v := z ≫ i₂ U V
  obtain ⟨N, hn⟩ := hU _ u
  obtain ⟨M, hm⟩ := hV _ v
  let α := quotientProj N
  let δ := α.comp (fundamentalGroupHom (i₁ U V) z)
  have hd : ((D.pull V.ι).pull (i₂ U V)).Fits (ker δ) := by
    have he : (D.pull V.ι).pull (i₂ U V) = (D.pull U.ι).pull (i₁ U V) := by
      rw [SplittingRule.pull_comp, SplittingRule.pull_comp, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    rw [he]
    intro F _ _ x b hb
    exact SplittingRule.Fits.restrict_ker (i₁ U V) z hn x hb
  have := isNormal_of_isRegular _ (hX.restrict V)
  have := IsNormalIntegral.of_stalks V.toScheme (IsNormal.stalk_normal (X := V.toScheme))
  obtain ⟨β, he⟩ := SplittingRule.descend_of_same_tests (i₂ U V) z
    (dense_fieldFrobeniusElements_normal (R.ι ≫ p) z) hm δ hd
  obtain ⟨χ, hχ, _⟩ := exists_character_extension_of_essSurj_sup U V hp z α β he.symm
  have he' : D.Effective (z ≫ R.ι) := by
    refine ⟨ker χ, h.fits_of_open hX U ((genericPoint_specializes a).mem_open U.isOpen ha.1) ?_⟩
    intro F _ _ x g hx hg
    refine SplittingRule.fits_on_open U.ι u
      (by simp only [u, R, Category.assoc, Scheme.homOfLE_ι]) χ ?_ x
      (by rwa [Scheme.Opens.range_ι]) hg
    intro K _ _ t b hb
    rw [hχ]
    exact mem_ker_quotientProj.trans (hn t hb)
  exact he'.realizable

end IsCoveringDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
