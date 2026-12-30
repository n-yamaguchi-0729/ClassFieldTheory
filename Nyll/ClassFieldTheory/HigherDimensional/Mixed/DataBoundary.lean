/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataInertia
public import Nyll.EtaleFundamentalGroups.CoveringData.RuleDescent
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.UnramifiedExtension
import Nyll.SchemeTheory.Divisors.PrincipalNeighbourhood
import Nyll.SchemeTheory.LocalGeometry.Normality

/-! # Extension of a realization across a Cartier divisor -/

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
open EtaleFundamentalGroups EtaleFundamentalGroups.CartierBoundary

namespace IsCoveringDatum

variable [IsIntegral X] [IsAffine X] (h : IsCoveringDatum p D) (hX : IsRegular X)

include h hX in
/-- A realizing kernel on the complement contains the entire kernel
of the map on fundamental groups. -/
theorem contains_boundary [IsLocallyNoetherian X] (B : X.EffectiveCartierDivisor)
    [IsIntegral B.val.supportComplement.toScheme] (w : Spec (.of L) ⟶ B.val.supportComplement)
    (N : OpenNormalSubgroup π₁ᵉᵗ(w)) (hn : (D.pull B.val.supportComplement.ι).Fits N) :
    (fundamentalGroupHom B.val.supportComplement.ι w).toMonoidHom.ker ≤ N.toSubgroup := by
  obtain ⟨W, hW, y, hy⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber w) N
  let f := galoisObjectQuotientMonoidHom (fiber w) π₁ᵉᵗ(w) W y
  have hk : f.ker = N.toSubgroup :=
    (galoisObjectQuotientMonoidHom_ker (fiber w) π₁ᵉᵗ(w) W y).trans hy
  have hu : IsBoundaryUnramified B W := by
    apply h.boundaryUnramified_of_deckTest hX B W
    exact deckTest_of_fits hn W y (fun g => by
      change g ∈ f.ker ↔ g ∈ N.toSubgroup
      rw [hk])
  have hr : B.IsAmbientRegularAlongSupport :=
    fun x _ => ((isRegular_iff_regular_stalks _).mp hX).2 x
  intro g hg
  have he := kernel_le_boundaryUnramifiedKernelIntersection B hr w hg
  simp only [boundaryUnramifiedKernelIntersection, Subgroup.mem_iInf] at he
  rw [← hk]
  exact he W hW y hu

include h hX in
theorem effective_of_boundary [IsLocallyNoetherian X] (B : X.EffectiveCartierDivisor)
    [IsIntegral B.val.supportComplement.toScheme] (w : Spec (.of L) ⟶ B.val.supportComplement)
    (he : (D.pull B.val.supportComplement.ι).Effective w) :
    D.Effective (w ≫ B.val.supportComplement.ι) := by
  obtain ⟨N, hn⟩ := he
  let U := B.val.supportComplement
  have := isNormal_of_isRegular X hX
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  have hk : (fundamentalGroupHom U.ι w).toMonoidHom.ker ≤ (quotientProj N).toMonoidHom.ker :=
    fun _ hg => quotientProj_eq_one_iff.mpr (h.contains_boundary hX B w N hn hg)
  obtain ⟨χ, hχ⟩ := exists_character_descent_of_compactification_kernel U.ι w (quotientProj N) hk
  have hf : (D.pull U.ι).Fits (ker (χ.comp (fundamentalGroupHom U.ι w))) := by
    intro F _ _ x g hg
    rw [hχ]
    exact mem_ker_quotientProj.trans (hn x hg)
  let a : U.toScheme := Classical.arbitrary _
  refine ⟨ker χ, h.fits_of_open hX U
    ((genericPoint_specializes a.val).mem_open U.isOpen a.property) ?_⟩
  intro F _ _ x g hx hg
  exact SplittingRule.fits_on_open U.ι w rfl χ hf x (by rwa [Scheme.Opens.range_ι]) hg

include h hX in
/-- An arbitrary nonempty open of a regular affine suffices. -/
theorem effective_affine_of_open (z : Spec (.of Ω) ⟶ X) (U : X.Opens)
    [IsIntegral U.toScheme] (w : Spec (.of L) ⟶ U.toScheme) (he : (D.pull U.ι).Effective w) :
    D.Effective z := by
  have := p.arithmetic_locallyNoetherian
  let u : U.toScheme := Classical.arbitrary _
  obtain ⟨B, hd, hl⟩ := Scheme.exists_cartier_complement_le U u
  let V := B.val.supportComplement
  have : Nonempty V.toScheme := ⟨⟨u.val, hd⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  let v := V.toScheme.algClosedPointHom ⟨u.val, hd⟩
  have hv := he.pull (X.homOfLE hl) v
  rw [SplittingRule.pull_comp, Scheme.homOfLE_ι] at hv
  exact (h.effective_of_boundary hX B v hv).repoint z

end IsCoveringDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
