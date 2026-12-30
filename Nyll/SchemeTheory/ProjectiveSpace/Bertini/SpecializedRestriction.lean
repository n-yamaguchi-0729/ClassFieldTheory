/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.SmoothFiniteSet
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemFiniteness
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingFamilyDivisorsOnX

/-! # Specializing a linear system with a base locus

The specialized divisor contains the base subscheme after any field extension.
Its restriction to the complement agrees with the specialization of the system
on that open subscheme. This lets us check smoothness in two steps.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.Bertini

namespace Stacks.SectionsVanishingOnSubscheme

private theorem comap_subschemeι_factors_specializedDivisor (D : FamilyDivisors.{u, u})
    (I : D.X.IdealSheafData)
    (hv : ∀ v, pullbackGlobalSections I.subschemeι D.L (D.sectionOf v) = 0)
    (K : Type u) [Field K] [Algebra D.k K] (a : Fin (Module.finrank D.k D.V) → K) :
    ∃ g, g ≫ (D.specializedDivisor K a).subschemeι =
      (I.comap (D.baseChangeToX K)).subschemeι := by
  let p := D.baseChangeToX K
  let j := (I.comap p).subschemeι
  apply (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _
    ((Scheme.Modules.pullback p).obj D.L) (D.specializedSection K a) j).mp
  have h (v : D.V) : pullbackGlobalSections j ((Scheme.Modules.pullback p).obj D.L)
      (pullbackGlobalSections p D.L (D.sectionOf v)) = 0 := by
    refine pullbackGlobalSections_injective_pullbackComp j p D.L ?_
    simp only [map_zero, SectionsEqualizer.pullbackGlobalSections_comp]
    rw [show j ≫ p = _ from (I.isPullback_comap p).w,
      ← SectionsEqualizer.pullbackGlobalSections_comp, hv, map_zero, map_zero]
  rw [FamilyDivisors.specializedSection, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [SectionsEqualizer.pullbackGlobalSections_smul, h, smul_zero]

private theorem zeroScheme_sum_smul_restrict {X U A B : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (q : A ⟶ X) (j : B ⟶ A) (p : B ⟶ U) (u : U ⟶ X) (hp : j ≫ q = p ≫ u)
    {ι : Type*} [Fintype ι] (c : ι → Γ(A, ⊤)) (r : ι → Γ(B, ⊤))
    (hr : ∀ i, j.appTop (c i) = r i) (s : ι → Γ(L, ⊤)) :
    zeroScheme B ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback u).obj L))
        (∑ i, r i • pullbackGlobalSections p ((Scheme.Modules.pullback u).obj L)
          (pullbackGlobalSections u L (s i))) =
      (zeroScheme A ((Scheme.Modules.pullback q).obj L)
        (∑ i, c i • pullbackGlobalSections q L (s i))).comap j := by
  rw [← zeroScheme_sum_smul_comap L q j (p ≫ u) hp c r hr s]
  apply zeroScheme_eq_of_iso
    (L := (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback u).obj L))
    (M := (Scheme.Modules.pullback (p ≫ u)).obj L) ((Scheme.Modules.pullbackComp p u).app L)
  simp only [map_sum, Scheme.Modules.Hom.app_smul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (r i • ·) ?_
  exact SectionsEqualizer.pullbackGlobalSections_comp p u L (s i)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (I : X.IdealSheafData) {L : X.Modules} [IsInvertibleModule X L] (n : ℤ)
    (K : Type u) [Field K] [Algebra k K]
    (a : Fin (Module.finrank k (vanishingSections k f I L n)) → K)

/-- All members of the system over all field extensions contain every point
lying over the support of the base subscheme. -/
theorem mem_specializedDivisor_of_mem_support
    (x : (familyDivisorsOnX k f I (L := L) n).baseChange K)
    (hx : (familyDivisorsOnX k f I (L := L) n).baseChangeToX K x ∈ I.support) :
    x ∈ ((familyDivisorsOnX k f I (L := L) n).specializedDivisor K a).support := by
  let D := familyDivisorsOnX k f I (L := L) n
  obtain ⟨g, hg⟩ := comap_subschemeι_factors_specializedDivisor D I (fun v ↦ v.property) K a
  have h : x ∈ Set.range (I.comap (D.baseChangeToX K)).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    exact hx
  obtain ⟨z, rfl⟩ := h
  rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨g z, congrArg (fun t ↦ t z) hg⟩


/-- Restricting the divisor to the open complement of the base subscheme
commutes with specialization over a field extension. -/
theorem specializedDivisor_restrict :
    let D := familyDivisorsOnX k f I (L := L) n
    let E := familyDivisors k f I (L := L) n
    let _ : Algebra E.k K := (inferInstance : Algebra k K)
    ∃ j : E.baseChange K ⟶ D.baseChange K,
      IsPullback (E.baseChangeToX K) j (openComplement I).ι (D.baseChangeToX K) ∧
      j ≫ D.baseChangeToSpec K = E.baseChangeToSpec K ∧
      E.specializedDivisor K a = (D.specializedDivisor K a).comap j := by
  intro D E alg
  let u := (openComplement I).ι
  let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have he : IsPullback (E.baseChangeToX K) (E.baseChangeToSpec K) (u ≫ f) t :=
    E.isPullback_baseChange K
  have hd : IsPullback (D.baseChangeToX K) (D.baseChangeToSpec K) f t :=
    D.isPullback_baseChange K
  have hw : (E.baseChangeToX K ≫ u) ≫ f = E.baseChangeToSpec K ≫ t := by
    exact (Category.assoc _ _ _).trans he.w
  let j := hd.lift _ _ hw
  have hq : j ≫ D.baseChangeToX K = E.baseChangeToX K ≫ u := hd.lift_fst _ _ hw
  have hr : j ≫ D.baseChangeToSpec K = E.baseChangeToSpec K := hd.lift_snd _ _ hw
  refine ⟨j, IsPullback.of_bot ?_ hq.symm hd, hr, ?_⟩
  · rw [hr]
    exact he
  have hcoeff (i : Fin (Module.finrank k (vanishingSections k f I L n))) :
      j.appTop (D.baseChangeScalar K (a i)) = E.baseChangeScalar K (a i) := by
    let b := (Scheme.ΓSpecIso (.of K)).inv (a i)
    change j.appTop ((D.baseChangeToSpec K).appTop b) = (E.baseChangeToSpec K).appTop b
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hr]
  exact @zeroScheme_sum_smul_restrict X E.X _ _ D.L D.isInvertible (D.baseChangeToX K) j
    (E.baseChangeToX K) u
    hq _ _ (fun i ↦ D.baseChangeScalar K (a i)) (fun i ↦ E.baseChangeScalar K (a i))
    hcoeff (fun i ↦ D.sectionOf (D.basis i))

private theorem smoothAt_of_open_comap {A B T : Scheme.{u}}
    (J : A.IdealSheafData) (p : A ⟶ T) (j : B ⟶ A) [IsOpenImmersion j]
    (hs : Smooth ((J.comap j).subschemeι ≫ j ≫ p))
    (z : J.subscheme) (hz : J.subschemeι z ∈ Set.range j) :
    InfinitesimalLifting.SmoothAt (J.subschemeι ≫ p) z := by
  obtain ⟨i, sq⟩ : ∃ i, IsPullback (J.comap j).subschemeι i j J.subschemeι :=
    ⟨_, J.isPullback_comap j⟩
  obtain ⟨x, hx⟩ := hz
  obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback sq x z hx
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    sq inferInstance
  rw [← hw]
  refine InfinitesimalLifting.smoothAt_of_smooth_comp _ _ ?_ _
  rw [← Category.assoc, ← sq.w, Category.assoc]
  exact hs

/-- Smoothness off the base subscheme and smoothness of the universal family
at the prescribed points imply smoothness of the entire specialization. -/
theorem smooth_specializedDivisor_of_smooth_restriction [sm : Smooth f] :
    let D := familyDivisorsOnX k f I (L := L) n
    let E := familyDivisors k f I (L := L) n
    let _ : Algebra E.k K := (inferInstance : Algebra k K)
    ∀ U : D.parameterBase.Opens,
      (∀ y : D.universalDivisorScheme, D.universalFamilyMap y ∈ U →
        (D.universalDivisor.subschemeι ≫ D.parameterProjection) y ∈ I.support →
          y ∈ D.universalFamilyMap.smoothLocus) →
      (∀ t : Spec (.of K), D.parameterPoint a t ∈ U) →
      Smooth ((E.specializedDivisor K a).subschemeι ≫ E.baseChangeToSpec K) →
      Smooth ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K) := by
  intro D E alg U hu ha hs
  have : Smooth D.toBase := sm
  obtain ⟨j, hsq, hj, hdiv⟩ := specializedDivisor_restrict k f I (L := L) n K a
  have : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hsq (inferInstanceAs (IsOpenImmersion (openComplement I).ι))
  apply InfinitesimalLifting.smooth_of_forall_smoothAt
  intro z
  by_cases h : D.baseChangeToX K ((D.specializedDivisor K a).subschemeι z) ∈ I.support
  · exact D.smoothAt_specializedDivisor_of_universal U hu K a ha z h
  refine smoothAt_of_open_comap _ _ j ?_ z ?_
  · rw [hj, ← hdiv]
    exact hs
  obtain ⟨y, _, hy⟩ := Scheme.exists_preimage_of_isPullback hsq
    ⟨D.baseChangeToX K ((D.specializedDivisor K a).subschemeι z), h⟩
    ((D.specializedDivisor K a).subschemeι z) rfl
  exact ⟨y, hy⟩

end Stacks.SectionsVanishingOnSubscheme
