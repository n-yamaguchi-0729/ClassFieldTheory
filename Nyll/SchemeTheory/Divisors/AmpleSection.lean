/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData

import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.StalkDepthTwo
import StacksFrontier.Topology.Dimension.SpecializingSurjection

/-! # Connectedness of ample sections in finite étale covers

For a connected smooth proper scheme of dimension at least two over a field,
the zero scheme of any section of an ample line bundle remains connected
in every connected finite étale cover. No smoothness of the zero scheme
or condition on the characteristic of the field is needed. Over a geometrically
integral base variety the zero scheme is geometrically connected.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- Read invertibility on the structure sheaf in the form used by ampleness. -/
scoped instance isInvertible_toRingedSpace_of_sheafObj
    {X : Scheme.{u}} (L : X.Modules)
    [h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L := h

end Scheme.Modules

open scoped Scheme.Modules

variable {k : Type u} [Field k] {X V : Scheme.{u}}

/-- Enriques–Severi–Zariski for a section of an ample line bundle on a
smooth proper connected scheme over a field, including the zero section. -/
theorem connectedSpace_zeroScheme_of_smooth_of_isAmple
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [ConnectedSpace X]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (s : Γ(L, ⊤)) :
    ConnectedSpace (zeroScheme X L s).subscheme := by
  by_cases hs : s = 0
  · let i := (zeroScheme X L s).subschemeι
    obtain ⟨r, hr⟩ :=
      (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L s (𝟙 X)).mp
        (by rw [hs, map_zero])
    have : IsSplitEpi i := IsSplitEpi.mk' ⟨r, hr⟩
    have : IsIso i := isIso_of_mono_of_isSplitEpi i
    exact i.homeomorph.connectedSpace_iff.mpr inferInstance
  have : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace p
  obtain ⟨t, ht⟩ : ∃ t : L.sections, t.eval (op ⊤) = s :=
    ⟨Stacks.SheafOfModules.sectionsOfTop L s,
      Stacks.SheafOfModules.sectionsOfTop_eval_top L s⟩
  have hreg := isRegularSection_of_eval_top_ne_zero L t (fun hz ↦ hs (ht.symm.trans hz))
  have h := Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple k p L hL t
    hreg (two_le_depth_stalk_of_smooth_of_irreducible k p hdim)
  rw [ht] at h
  exact h

/-- For any affine map from another smooth proper connected scheme of dimension at
least two, the inverse image is the zero scheme of an ample section on that scheme.
The two schemes need not be defined over the same field. -/
theorem connectedSpace_pullback_zeroScheme_of_affine
    (q : V ⟶ Spec (.of k)) [Smooth q] [IsProper q] [ConnectedSpace V]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim V)
    (s : Γ(L, ⊤)) (g : V ⟶ X) [IsAffineHom g] :
    ConnectedSpace ↥(pullback (zeroScheme X L s).subschemeι g) := by
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace q
  have h := connectedSpace_zeroScheme_of_smooth_of_isAmple q
    ((Scheme.Modules.pullback g).obj L) (Scheme.Modules.isAmple_pullback_of_isAffineHom g L hL)
    hdim (pullbackGlobalSections g L s)
  have heq : zeroScheme V ((Scheme.Modules.pullback g).obj L)
      (pullbackGlobalSections g L s) = (zeroScheme X L s).comap g :=
    Stacks.Divisors.zeroScheme_pullback g L s
  rw [heq] at h
  let D := zeroScheme X L s
  let e := D.comapIso g ≪≫ pullbackSymmetry g D.subschemeι
  exact (Scheme.homeoOfIso e).connectedSpace_iff.mp h

/-- Every connected finite étale cover of a smooth proper connected scheme
of dimension at least two stays connected on an ample section. -/
theorem connectedSpace_pullback_zeroScheme_of_finite_etale
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [ConnectedSpace X]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (s : Γ(L, ⊤))
    (g : V ⟶ X) [IsFinite g] [Etale g] [ConnectedSpace V] :
    ConnectedSpace ↥(pullback (zeroScheme X L s).subschemeι g) := by
  have hg : Function.Surjective g := by
    rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨g.isClosedMap.isClosed_range, g.isOpenMap.isOpen_range⟩
      (Set.range_nonempty g)
  have hd : (2 : WithBot ℕ∞) ≤ topologicalKrullDim V :=
    hdim.trans (Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      g g.continuous hg (.inl g.isClosedMap.specializingMap))
  exact connectedSpace_pullback_zeroScheme_of_affine (g ≫ p) L hL hd s g

/-- The zero scheme of an ample section on a smooth proper geometrically integral
scheme of dimension at least two is geometrically connected. -/
theorem geometricallyConnected_zeroScheme_of_smooth_of_isAmple
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (s : Γ(L, ⊤)) :
    GeometricallyConnected ((zeroScheme X L s).subschemeι ≫ p) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ _
  let t : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : IsIntegral (pullback p t) :=
    GeometricallyIntegral.geometrically_isIntegral (f := p) t _ _ (.of_hasPullback _ _)
  have : IsAffineHom (pullback.fst p t) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback p t).flip inferInstance
  have hd : (2 : WithBot ℕ∞) ≤ topologicalKrullDim ↥(pullback p t) :=
    hdim.trans_eq (topologicalKrullDim_baseChange k K (pullback.fst p t) (pullback.snd p t) p
      (.of_hasPullback _ _)).symm
  have h := connectedSpace_pullback_zeroScheme_of_affine (pullback.snd p t)
    L hL hd s (pullback.fst p t)
  exact (Scheme.homeoOfIso (pullbackRightPullbackFstIso p t
    (zeroScheme X L s).subschemeι)).connectedSpace_iff.mp h

end AlgebraicGeometry
